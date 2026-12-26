"""The covariance between folds, read while two of the K models train, with no extra fit.

:class:`cvtrace.cvprobe.CVProbe` runs one stored training path forward and another one backward.
The same number can be read forward only.  While the model of fold ``k`` trains, a tangent follows
it: the first-order effect of ``h`` random training rows of fold ``l``, each with a random sign.
What this does to the held-out losses of fold ``k`` drives a second tangent, which follows the
model of fold ``l``.  Nothing is stored on the way.
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Callable, Mapping
from contextlib import contextmanager
from functools import partial

import numpy as np
import torch
from scipy.stats import norm
from torch import Tensor, nn
from torch.func import functional_call, grad, jvp

from .._checks import check_count, check_level, check_scalar
from .._ci import CrossValCI
from .blackbox import CLEAR, NO_SPREAD, draw_folds, loss_result

PEEK = 64  # entries of every parameter tensor that are compared after each step


# ------------------------------------------------------------------- what the optimizers compute
def _sgd(p, g, state, group):
    """One step of ``torch.optim.SGD``.  It is linear, so tangents take the same step."""
    momentum = group["momentum"]
    if group["weight_decay"]:
        g = g + group["weight_decay"] * p
    if momentum:
        first = "momentum_buffer" not in state
        buffer = g if first else momentum * state["momentum_buffer"] + (1 - group["dampening"]) * g
        state = {"momentum_buffer": buffer}
        g = g + momentum * buffer if group["nesterov"] else buffer
    return p - group["lr"] * g, state


def _adam(p, g, state, group, t, decoupled):
    """One step of ``torch.optim.Adam`` or ``AdamW``, number ``t`` from one."""
    lr, (b1, b2), decay = group["lr"], group["betas"], group["weight_decay"]
    if decoupled:
        p = p * (1 - lr * decay)
    elif decay:
        g = g + decay * p
    m = b1 * state["exp_avg"] + (1 - b1) * g
    v = b2 * state["exp_avg_sq"] + (1 - b2) * g * g
    root = (v / (1 - b2**t)).sqrt() + group["eps"]
    return p - lr / (1 - b1**t) * m / root, {"exp_avg": m, "exp_avg_sq": v}


def _adam_tangent(p, g, state, u, dg, d, group, t, decoupled, smoothing):
    """Derivative of the step, with the smoothed root that :func:`cvtrace.cvprobe.adam` explains.

    ``eps`` stays outside of the root, as in PyTorch, so that ``smoothing=0`` is the derivative.
    """
    lr, (b1, b2), decay = group["lr"], group["betas"], group["weight_decay"]
    if decoupled:
        u = u * (1 - lr * decay)
    elif decay:
        g, dg = g + decay * p, dg + decay * u
    m = b1 * state["exp_avg"] + (1 - b1) * g
    v = (b2 * state["exp_avg_sq"] + (1 - b2) * g * g) / (1 - b2**t)
    dm = b1 * d["exp_avg"] + (1 - b1) * dg
    dv = b2 * d["exp_avg_sq"] + 2 * (1 - b2) * g * dg
    root = (v + smoothing**2 * v.mean()).sqrt()
    below = root + group["eps"]
    bend = torch.where(root > 0, m / below * (dv / (1 - b2**t) / below) / (2 * root), 0)
    return u - lr / (1 - b1**t) * (dm / below - bend), {"exp_avg": dm, "exp_avg_sq": dv}


class _Rule:
    """The step of a PyTorch optimizer, written out for values and for tangents."""

    def __init__(self, optimizer, smoothing):
        kinds = {torch.optim.SGD: "sgd", torch.optim.Adam: "adam", torch.optim.AdamW: "adam"}
        self.kind = kinds.get(type(optimizer))
        if self.kind is None:
            raise ValueError(f"{type(optimizer).__name__} is not supported: use torch.optim.SGD, "
                             "Adam or AdamW, or cross_val_ci, which takes any optimizer")
        for group in optimizer.param_groups:
            for option in ("amsgrad", "maximize"):
                if group.get(option):
                    raise ValueError(f"{option}=True is not supported")
        self.optimizer, self.smoothing = optimizer, smoothing
        self.decoupled = isinstance(optimizer, torch.optim.AdamW)

    def tangent_state(self, p):
        """Tangents of what the optimizer remembers about ``p``, zero before the first step."""
        slots = () if self.kind == "sgd" else ("exp_avg", "exp_avg_sq")
        return {slot: torch.zeros_like(p) for slot in slots}

    def _before(self, p, part):
        """The memory of the optimizer before the step, and the number of the step."""
        state = self.optimizer.state.get(p, {})
        if self.kind == "sgd":
            buffer = state.get("momentum_buffer")
            return ({} if buffer is None else {"momentum_buffer": part(buffer)}), None
        if not state:
            return dict.fromkeys(("exp_avg", "exp_avg_sq"), torch.zeros_like(part(p))), 1
        return {k: part(state[k]) for k in ("exp_avg", "exp_avg_sq")}, int(state["step"]) + 1

    def _decoupled(self, group):
        return self.decoupled or bool(group.get("decoupled_weight_decay"))

    def value(self, p, g, group, part):
        """Where the step will take the entries ``part`` of ``p``."""
        state, t = self._before(p, part)
        if self.kind == "sgd":
            return _sgd(part(p), part(g), state, group)[0]
        return _adam(part(p), part(g), state, group, t, self._decoupled(group))[0]

    def tangent(self, p, g, u, dg, d, group):
        """The tangents of ``p`` and of the memory after the step."""
        state, t = self._before(p, lambda a: a)
        if self.kind == "sgd":
            # The buffer appears with the first gradient, that of the tangent perhaps later.
            return _sgd(u, dg, {name: d.get(name, torch.zeros_like(u)) for name in state}, group)
        return _adam_tangent(p, g, state, u, dg, d, group, t, self._decoupled(group),
                             self.smoothing)


# ------------------------------------------------------------------------------- the user's model
class _Bound(nn.Module):
    """``function(model, *batch)`` as a module, so that ``functional_call`` can swap parameters."""

    def __init__(self, model, function):
        super().__init__()
        self.model, self.function = model, function

    def forward(self, *batch):
        return self.function(self.model, *batch)


def _plain_kernels():
    """Attention without fused kernels, which have no second derivative."""
    try:
        from torch.nn.attention import SDPBackend, sdpa_kernel
    except ImportError:  # PyTorch 2.2
        return torch.backends.cuda.sdp_kernel(enable_flash=False, enable_mem_efficient=False)
    return sdpa_kernel(SDPBackend.MATH)


def _forward_mode():
    """Load the rules that PyTorch compiles at the first forward derivative, without its warning."""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", FutureWarning)
        try:
            import torch._decomp.decompositions_for_jvp  # noqa: F401
        except ImportError:  # it is private and may move
            pass


def _rows_of(batch, size, part):
    """The rows ``part`` of every tensor of a batch that has one entry per row."""
    if isinstance(batch, Tensor):
        return batch[part] if batch.ndim and len(batch) == size else batch
    if isinstance(batch, Mapping):
        return {key: _rows_of(value, size, part) for key, value in batch.items()}
    if isinstance(batch, tuple | list):
        return tuple(_rows_of(value, size, part) for value in batch)
    return batch


def _batch_norm(module, name, share, seen, x):
    """Batch normalisation written out, with row ``i`` counted ``share[i]`` times in the statistics.

    With equal shares it is what the module computes.  A row with share zero passes through and
    changes nothing for the other rows.  The statistics of the batch are left in ``seen``.
    """
    wide, kind = [1, -1] + [1] * (x.ndim - 2), x.dtype
    x = x.to(module.running_mean.dtype)  # with autocast it may be a short one
    if module.training:
        if name in seen:
            raise ValueError(f"the batch normalisation {name} is used twice in one pass, which is "
                             "not supported here; use cross_val_ci")
        if len(x) != len(share):
            raise ValueError(f"the batch normalisation {name} sees {len(x)} rows in a batch of "
                             f"{len(share)}, so they are not the rows of the data; use "
                             "cross_val_ci")
        share = share.to(x.dtype).reshape([-1] + [1] * (x.ndim - 1))
        along, count = [0, *range(2, x.ndim)], share.sum() * math.prod(x.shape[2:])
        mean = (share * x).sum(along) / count
        x = x - mean.reshape(wide)
        variance = (share * x * x).sum(along) / count
        seen[name] = {"running_mean": mean, "running_var": variance * count / (count - 1)}
    else:  # PyTorch has no derivative with respect to the running averages
        x, variance = x - module.running_mean.reshape(wide), module.running_var
    x = x / (variance.reshape(wide) + module.eps).sqrt()
    if module.affine:
        x = x * module.weight.reshape(wide) + module.bias.reshape(wide)
    return x.to(kind)


@contextmanager
def _evaluating(model):
    """Eval mode, and afterwards every module as it was."""
    before = [(m, m.training) for m in model.modules()]
    model.eval()
    try:
        yield
    finally:
        for m, training in before:
            m.training = training


def _squares(tensors) -> float:
    """The sum of squares of all entries, in double precision as far as the device allows."""
    return sum(float(torch.linalg.vector_norm(a.detach())) ** 2 for a in tensors)


def _one_per_row(value, size):
    if isinstance(value, Tensor) and value.shape == (size,):
        return value
    shape = tuple(value.shape) if isinstance(value, Tensor) else type(value).__name__
    raise ValueError(f"loss and score must return one number per row, shape ({size},), not {shape}")


class _Run:
    """One fold model while it trains: its parameters by name and its tangents, one per round."""

    def __init__(self, probe, model, optimizer, tangents):
        _forward_mode()
        self.probe, self.model = probe, getattr(model, "_orig_mod", model)  # not the compiled one
        self.rule = _Rule(optimizer, probe.smoothing)
        groups = {id(p): group for group in optimizer.param_groups for p in group["params"]}
        self.names = {name: p for name, p in _Bound(self.model, None).named_parameters()
                      if id(p) in groups and p.requires_grad}
        if len(self.names) < sum(p.requires_grad for g in optimizer.param_groups
                                 for p in g["params"]):
            raise ValueError("the optimizer holds parameters that are not in the model")
        self.group = {name: groups[id(p)] for name, p in self.names.items()}
        self.norms = {name: m for name, m in _Bound(self.model, None).named_modules()
                      if isinstance(m, nn.modules.batchnorm._BatchNorm)}
        for name, m in self.norms.items():
            if isinstance(m, nn.SyncBatchNorm) or m.running_mean is None:
                raise ValueError(f"the batch normalisation {name.removeprefix('model.')} is "
                                 "synchronised or keeps no running averages; use cross_val_ci")
        self.batches = {name: int(m.num_batches_tracked) for name, m in self.norms.items()}
        self.others = {name: b.clone() for name, b in self._other_buffers()}
        self.before = {name: a.clone() for name, a in self.running().items()}
        self.averages = [{name: torch.zeros_like(a) for name, a in self.before.items()}
                         for _ in range(tangents)]
        self.tangents = [{name: torch.zeros_like(p) for name, p in self.names.items()}
                         for _ in range(tangents)]
        self.memory = [{name: self.rule.tangent_state(p) for name, p in self.names.items()}
                       for _ in range(tangents)]
        self.moving = [False] * tangents  # a tangent is zero until its first source row appears
        self.expected, self.noise, self.steps, self._replaying = None, None, 0, False
        self.devices = sorted({p.device.index for p in self.names.values()
                               if p.device.type == "cuda"})
        self._hook = self.model.register_forward_pre_hook(self._remember_noise)

    # The masks of dropout are drawn when the user calls the model.  The state of the generators at
    # that moment is kept, so that the passes made here meet the same masks.
    def _generators(self):
        return [torch.get_rng_state(), *(torch.cuda.get_rng_state(i) for i in self.devices)]

    def _rewind(self):
        if self.noise is not None:
            torch.set_rng_state(self.noise[0])
            for i, state in zip(self.devices, self.noise[1:], strict=True):
                torch.cuda.set_rng_state(state, i)

    def _remember_noise(self, module, args):
        if module.training and self.noise is None and not self._replaying:
            self.noise = self._generators()

    @contextmanager
    def _replay(self):
        self._replaying = True
        try:
            with torch.random.fork_rng(devices=self.devices), _plain_kernels():
                yield
        finally:
            self._replaying = False

    def values(self):
        return {name: p.detach() for name, p in self.names.items()}

    def _other_buffers(self):
        """What the model stores besides its parameters and batch normalisation."""
        known = {f"{name}.{what}" for name in self.norms
                 for what in ("running_mean", "running_var", "num_batches_tracked")}
        return [(name, b) for name, b in _Bound(self.model, None).named_buffers()
                if name not in known]

    def running(self):
        """The running averages of batch normalisation, by name."""
        return {f"{name}.{what}": getattr(m, what).detach() for name, m in self.norms.items()
                for what in ("running_mean", "running_var")}

    def call(self, function, params, batch, size, share=None):
        """One number per row, from ``function`` at other values of the parameters.

        ``share`` says how often every row counts in the statistics of batch normalisation, by
        default once.  Returns these statistics as well.
        """
        self._rewind()
        bound, seen = _Bound(self.model, function), {}
        fixed = {name: b.clone() for name, b in bound.named_buffers()}  # may change in place
        if share is None:
            share = torch.ones(size, device=next(iter(params.values())).device)
        usual = {name: m.__dict__.get("forward") for name, m in self.norms.items()}
        try:
            for name, m in self.norms.items():
                m.forward = partial(_batch_norm, m, name, share, seen)
            value = functional_call(bound, {**fixed, **params}, batch)
        finally:
            for name, m in self.norms.items():
                m.__dict__.pop("forward", None)
                if usual[name] is not None:
                    m.forward = usual[name]
        return _one_per_row(value, size), seen

    # ------------------------------------------------------------------------------- one step
    def step(self, rows, batch, weight, forcing, removed):
        """Advance every tangent.  ``forcing`` and ``removed`` have one row per round."""
        self._check_arrival()
        size, params = len(rows), self.values()
        grads = {}
        for name, p in self.names.items():
            grads[name] = torch.zeros_like(p) if p.grad is None else p.grad
        for name, m in self.norms.items():
            self.batches[name] += m.training
        if self.steps & (self.steps - 1) == 0:  # steps 0, 1, 2, 4, 8, ...
            self._check_buffers()
            with self._replay():
                self._check_gradient(params, grads, batch, weight, size)
        scale, norm = self._clipping(grads)
        clipped = {name: scale * g for name, g in grads.items()} if scale < 1 else grads
        for r, (force, out) in enumerate(zip(forcing, removed, strict=True)):
            if not self.moving[r] and not bool(force.any()):
                continue
            self.moving[r] = True
            with self._replay():
                change = self._push(r, params, batch, weight, ~out, force, size)
            if scale < 1:  # the derivative of g -> max_norm * g / (|g| + 1e-6)
                along = sum((grads[name] * dg).sum() for name, dg in change.items())
                along = along / (norm * (norm + 1e-6))
                change = {name: scale * (dg - along * grads[name]) for name, dg in change.items()}
            with torch.no_grad():
                for name, p in self.names.items():
                    if p.grad is not None:
                        self.tangents[r][name], self.memory[r][name] = self.rule.tangent(
                            p, clipped[name], self.tangents[r][name], change[name],
                            self.memory[r][name], self.group[name])
        with torch.no_grad():
            self.expected = {name: (self._peek(p)(p).clone(),
                                    self._peek(p)(p).clone() if p.grad is None else self.rule.value(
                                        p, clipped[name], self.group[name], self._peek(p)))
                             for name, p in self.names.items()}
        self.before = {name: a.clone() for name, a in self.running().items()}
        self.noise, self.steps = None, self.steps + 1

    def _push(self, r, params, batch, weight, kept, forcing, size):
        """``sum_i weight_i (kept_i H_i u + forcing_i g_i)``, one Hessian-vector product.

        With batch normalisation the rows count in the statistics of the batch as they count in the
        loss, and the tangents of the running averages move along.
        """
        kept = kept.to(weight.dtype)
        if any(m.training for m in self.norms.values()) and float(kept.sum()) < 2:
            raise ValueError("a batch has fewer than two rows besides those that are followed, too "
                             "few for batch normalisation; use larger batches or a smaller h")

        def gradient(p, averages, tau):
            share = kept + tau * forcing

            def total(q):
                value, seen = self.call(self.probe.loss, {**q, **averages}, batch, size, share)
                return (weight * share * value).sum(), seen

            return grad(total, has_aux=True)(p)

        zero = weight.new_zeros(())
        change, seen = jvp(gradient, (params, self.running(), zero),
                           (self.tangents[r], self.averages[r], zero + 1))[1]
        for name, moved in seen.items():
            for what, new in moved.items():
                self._average(self.averages[r], name, what, new)
        return change

    def _average(self, averages, name, what, new):
        """One step of a running average, as the module takes it."""
        m, key = self.norms[name], f"{name}.{what}"
        share = 1 / float(m.num_batches_tracked) if m.momentum is None else m.momentum
        averages[key] = (1 - share) * averages[key] + share * new.to(averages[key].dtype)

    def _clipping(self, grads):
        """The factor of ``clip_grad_norm_``, one if the gradient is short, and the norm."""
        if self.probe.max_grad_norm is None:
            return 1.0, None
        norm = math.sqrt(_squares(grads.values()))
        return min(1.0, self.probe.max_grad_norm / (norm + 1e-6)), norm

    # ----------------------------------------------------------------------- nothing is assumed
    def _check_gradient(self, params, grads, batch, weight, size):
        """The gradient in ``.grad`` is that of the weighted sum of ``loss`` over these rows."""

        def total(q):
            value, seen = self.call(self.probe.loss, q, batch, size)
            return (weight * value).sum(), seen

        own, seen = grad(total, has_aux=True)(params)
        gap, whole = _squares(own[name] - grads[name] for name in own), _squares(own.values())
        if not math.isfinite(gap + whole):
            raise ValueError("the gradient is not finite; did the training diverge?")
        if gap > 0.02**2 * whole:
            raise ValueError(
                "the gradient in .grad is not that of loss(model, *batch).mean() over the rows "
                "given to step. Call step after one backward() and before clipping, on the same "
                "batch; pass weight= if the training loss is not the mean. Accumulated or scaled "
                "gradients and penalties inside the loss are not supported")
        averages = dict(self.before)
        for name, new in seen.items():
            for what in new:
                self._average(averages, name, what, new[what])
        for name, now in self.running().items():
            off = float((now - averages[name]).abs().max())
            if off > 1e-3 * float((now - self.before[name]).abs().max() + now.abs().max()):
                raise ValueError(f"{name.removeprefix('model.')} is not where one pass over this "
                                 "batch leads it. Call the model once per step in training mode, "
                                 "and evaluate it in eval mode")
        if self.steps == 0 and size > 3:
            self._check_rows(params, batch, size, weight.device)

    def _check_rows(self, params, batch, size, device):
        """The first half of the batch does not notice that the other rows are exchanged."""
        half, place, found = (size + 1) // 2, torch.arange(size), []
        first = (place < half).float().to(device)  # only these count in batch normalisation
        for rows in (batch, _rows_of(batch, size, place % half)):
            value = self.call(self.probe.loss, params, rows, size, first)[0][:half]
            found.append((value, torch.cat(self._generators())))
        (value, drew), (other, drew_other) = found
        if not torch.equal(drew, drew_other):
            return  # the number of random numbers depends on the rows, and so do the masks
        if not torch.allclose(other, value, rtol=1e-3, atol=1e-3 * float(value.abs().mean())):
            raise ValueError("the training loss of a row depends on the other rows of its batch, "
                             "so a row has no loss of its own; use cross_val_ci")

    def _check_buffers(self):
        for name, now in self._other_buffers():
            if name not in self.others or not torch.equal(now, self.others[name]):
                raise ValueError(f"training changed {name.removeprefix('model.')}, a state of the "
                                 "model that is no parameter, and its effect is not followed; use "
                                 "cross_val_ci")

    @staticmethod
    def _peek(p):
        stride = max(1, p.numel() // PEEK)
        return lambda a: a.detach().reshape(-1)[::stride]

    def _check_arrival(self):
        """The last step of the optimizer led where the written-out step leads."""
        if self.expected is None:
            return
        for name, p in self.names.items():
            before, after = self.expected[name]
            now, eps = self._peek(p)(p), torch.finfo(p.dtype).eps
            allowed = 1e-2 * (after - before).abs().max() + 32 * eps * after.abs().max()
            if not bool((now - after).abs().max() <= allowed):
                raise ValueError(
                    f"after step {self.steps} the parameter {name.removeprefix('model.')} is not "
                    "where the optimizer should have led it. Possible reasons: the gradient was "
                    "clipped but max_grad_norm was not given, a gradient scaler skipped the step, "
                    "weights were averaged or a checkpoint was loaded. Then the reading would be "
                    "about another training; use cross_val_ci")

    # --------------------------------------------------------------------------------- the end
    def finish(self, batch, size, chunk):
        """Held-out losses, and their first-order changes along every tangent."""
        self._hook.remove()
        self._check_arrival()
        for name, m in self.norms.items():
            if int(m.num_batches_tracked) != self.batches[name]:
                raise ValueError(
                    f"the batch normalisation {name.removeprefix('model.')} saw "
                    f"{int(m.num_batches_tracked)} batches and not {self.batches[name]}. Call the "
                    "model once per step in training mode, and evaluate it in eval mode")
        self._check_buffers()
        params, averages = self.values(), self.running()
        values, changes = [], [[] for _ in self.tangents]
        fast = torch.backends.mha.get_fastpath_enabled()
        torch.backends.mha.set_fastpath_enabled(False)  # it has no derivative
        try:
            with self._replay(), _evaluating(self.model):
                for start in range(0, size, chunk):
                    part = slice(start, min(start + chunk, size))
                    rows = _rows_of(batch, size, part)

                    def score(q, a, rows=rows, length=part.stop - part.start):
                        return self.call(self.probe.score, {**q, **a}, rows, length)[0]

                    with torch.no_grad():
                        values.append(score(params, averages))
                    if self.tangents and not values[-1].is_floating_point():
                        raise ValueError(FLAT)
                    for out, u, a in zip(changes, self.tangents, self.averages, strict=True):
                        out.append(jvp(score, (params, averages), (u, a))[1].detach())
        finally:
            torch.backends.mha.set_fastpath_enabled(fast)
        return torch.cat(values), [torch.cat(c) for c in changes]


FLAT = ("the score has no derivative, like an error rate, so its covariance between folds cannot "
        "be read this way: use a smooth score such as the Brier score or the log loss, or "
        "cross_val_ci")


# ------------------------------------------------------------------------------------- the probe
class StreamingProbe:
    """Error bar for K-fold cross-validation of a network, read while the K models train.

    ::

        probe = StreamingProbe(loss, score, n=len(X), steps=steps)
        for k in range(5):
            model = Net()
            optimizer = torch.optim.AdamW(model.parameters(), lr=1e-3)
            train, test = probe.start(k, model, optimizer)          # row numbers
            for rows in batches(train):                             # ``steps`` of them
                optimizer.zero_grad()
                loss(model, X[rows], y[rows]).mean().backward()
                probe.step(rows, X[rows], y[rows])                  # before clipping
                optimizer.step()
            probe.finish(X[test], y[test])
        print(probe.result())

    Two of the K models are followed by tangents, the others are left alone.  Training is not
    changed, and nothing is written to disk.

    What it needs, and refuses to go without:

    * a training loss and a score with one value per row, twice and once differentiable;
    * rows that meet each other in batch normalisation at most.  Its statistics and running averages
      are followed too.  A contrastive loss mixes the rows in another way;
    * ``torch.optim.SGD``, ``Adam`` or ``AdamW``, one ``backward`` per step;
    * a number of steps fixed in advance.  Early stopping makes it depend on the data, and the best
      checkpoint is not the end of the path.

    :func:`cross_val_ci` has none of these limits and needs two more fits.

    Every round takes the time of three to eight more gradients per step of the two models.  It
    holds one more copy of the parameters and of the moments of the optimizer, and the second
    derivative needs up to three times the memory of a gradient.

    Parameters
    ----------
    loss, score
        ``loss(model, *batch)`` is the training loss and ``score(model, *batch)`` the evaluation
        loss, both with shape ``(batch,)``.  ``score`` is called in eval mode.
    n, cv, seed
        As in :func:`cross_val_ci`; ``seed`` also draws the rows that are followed.  Rows are the
        observations, there is no ``groups``.
    steps
        Optimizer steps of every fold model.
    pair
        The two folds that are read, in the order in which they are trained.
    h
        Rows followed in each of the two folds, by default ``ceil(1.5 sqrt(b))``, at most half.
    rounds
        Independent readings.  Their spread gives ``noise_sd``, so at least two are useful.
    max_grad_norm
        Set it if the training loop calls ``clip_grad_norm_`` with this value.
    limit
        As in :func:`cross_val_ci`.
    smoothing
        For Adam.  The derivative of its step is unbounded where all gradients so far were tiny, so
        the tangents have ``v + smoothing**2 * mean(v)`` in place of ``v``, with the mean over the
        parameter tensor.  With 0 they are the derivative itself.
    chunk
        Held-out rows that are scored at once.  ``score`` may move them to the device of the model.

    Examples
    --------
    >>> import torch
    >>> from cvtrace.torch import StreamingProbe
    >>> X = torch.randn(100, 5, generator=torch.Generator().manual_seed(0))
    >>> y = X[:, 0] + torch.randn(100, generator=torch.Generator().manual_seed(1))
    >>> def loss(model, x, y):
    ...     return (model(x)[:, 0] - y) ** 2
    >>> probe = StreamingProbe(loss, loss, n=100, steps=10)
    >>> for k in range(5):
    ...     model = torch.nn.Linear(5, 1)
    ...     optimizer = torch.optim.SGD(model.parameters(), 0.1)
    ...     train, test = probe.start(k, model, optimizer)
    ...     for rows in train.reshape(10, 8):
    ...         optimizer.zero_grad()
    ...         loss(model, X[rows], y[rows]).mean().backward()
    ...         probe.step(rows, X[rows], y[rows])
    ...         optimizer.step()
    ...     held_out_losses = probe.finish(X[test], y[test])
    >>> result = probe.result()
    >>> result.extra_fits, result.low < result.score < result.high
    (0, True)
    """

    def __init__(
        self, loss: Callable, score: Callable, n: int, steps: int, cv=5, *, seed: int = 0,
        pair: tuple[int, int] = (0, 1), h: int | None = None, rounds: int = 2,
        max_grad_norm: float | None = None, limit: float | None = None, smoothing: float = 0.1,
        chunk: int = 256,
    ):  # fmt: skip
        self.loss, self.score = loss, score
        self.split, largest = draw_folds(n, cv, seed)
        self.row_fold, K, b = self.split.row_fold, self.split.K, self.split.b
        self.steps, self.rounds = check_count("steps", steps), check_count("rounds", rounds)
        self.pair = tuple(check_count("pair", k, 0) for k in pair)
        if len(set(self.pair)) != 2 or len(self.pair) != 2 or max(self.pair) >= K:
            raise ValueError("pair must name two different folds")
        self.h = min(math.ceil(1.5 * math.sqrt(b)), b // 2) if h is None else check_count("h", h)
        if self.h > b:
            raise ValueError(f"h is at most the size of a fold, {b}")
        self.max_grad_norm = max_grad_norm
        if max_grad_norm is not None and check_scalar("max_grad_norm", max_grad_norm) <= 0:
            raise ValueError("max_grad_norm must be positive")
        self.smoothing = check_scalar("smoothing", smoothing)
        self.chunk = check_count("chunk", chunk)
        if self.smoothing < 0:
            raise ValueError("smoothing must not be negative")
        self.limit = float(largest if limit is None else limit)
        generator = torch.Generator().manual_seed(check_count("seed", seed, 0))
        first, second = self.pair
        # One row per round: a random sign at h rows of the second fold, a mark at h of the first.
        self.signs = self._draw(second, generator)
        self.signs *= 2 * torch.randint(0, 2, self.signs.shape, generator=generator) - 1
        self.chosen = self._draw(first, generator)
        self.forcing = {first: self.signs}
        self.losses = np.full(n, np.nan)
        self.readings: list[float] = []
        self._run, self._fold = None, None

    def _draw(self, fold, generator):
        rows = torch.as_tensor(np.flatnonzero(self.row_fold == fold))
        marked = torch.zeros(self.rounds, len(self.row_fold), dtype=torch.float64)
        for one in marked:
            one[rows[torch.randperm(len(rows), generator=generator)[: self.h]]] = 1
        return marked

    def start(self, fold: int, model: nn.Module, optimizer) -> tuple[Tensor, Tensor]:
        """Begin the model of ``fold``.  Returns its training rows and its held-out rows, sorted."""
        fold = check_count("fold", fold, 0)
        if fold >= self.split.K:
            raise ValueError(f"the folds are 0, ..., {self.split.K - 1}")
        if self._fold is not None:
            raise RuntimeError(f"call finish for fold {self._fold} first")
        if fold == self.pair[1] and fold not in self.forcing:
            raise RuntimeError(f"train fold {self.pair[0]} first: its held-out losses drive the "
                               f"reading of fold {fold}. Or set pair= to the order of your loop")
        self._run = (_Run(self, model, optimizer, self.rounds) if fold in self.pair
                     else _Plain(self, model))
        self._fold = fold
        return tuple(torch.as_tensor(np.flatnonzero(x)) for x in
                     (self.row_fold != fold, self.row_fold == fold))

    def step(self, rows, *batch, weight: Tensor | None = None) -> None:
        """Once per optimizer step, after ``backward()``, before clipping and ``optimizer.step()``.

        ``rows`` are the row numbers of the batch and ``batch`` what ``loss`` gets after the model.
        ``weight`` is the weight of every row in the training loss, by default ``1 / len(rows)``.
        It must not depend on the other rows: ``cross_entropy(weight=...)`` divides by the sum of
        the class weights in the batch, so take ``reduction="none"`` and divide by the batch size.
        """
        if self._fold is None:
            raise RuntimeError("call start first")
        if isinstance(self._run, _Plain):
            self._run.steps += 1
            return
        rows = torch.as_tensor(rows, device="cpu").long().reshape(-1)
        where = self.row_fold[rows.numpy()]
        if np.any(where == self._fold):
            raise ValueError("a held-out row is in the batch")
        p = next(iter(self._run.names.values()))
        if weight is None:
            weight = torch.full((len(rows),), 1 / len(rows), dtype=torch.float64)
        marked = self.signs if self._fold == self.pair[0] else self.chosen
        self._run.step(rows, batch, torch.as_tensor(weight).to(p.dtype).to(p.device),
                       self.forcing[self._fold][:, rows].to(p.dtype).to(p.device),
                       (marked[:, rows] != 0).to(p.device))

    def finish(self, *batch) -> Tensor:
        """After the last step, with the held-out rows in the order of ``start``.

        Returns their losses.
        """
        if self._fold is None:
            raise RuntimeError("call start first")
        fold, run = self._fold, self._run
        rows = np.flatnonzero(self.row_fold == fold)
        if run.steps != self.steps and (run.steps or isinstance(run, _Run)):
            raise ValueError(
                f"fold {fold} was trained for {run.steps} steps and not for {self.steps}. If the "
                "data decided when to stop, the reading misses a part of their influence: fix the "
                "number of steps, or use cross_val_ci")
        values, changes = run.finish(batch, len(rows), self.chunk)
        if not torch.isfinite(values).all():
            raise ValueError("score returned a value that is not finite; did the training diverge?")
        self.losses[rows] = values.detach().cpu().double().numpy()
        self._run = self._fold = None
        if changes:
            self._read(fold, rows, changes, run)
        return values

    def _read(self, fold, rows, changes, run):
        """Changes of the first fold force the second model; those of the second give ``C``."""
        b, h, K = self.split.b, self.h, self.split.K
        change = torch.stack(changes).cpu().double()
        if any(run.moving) and not change.any():
            raise ValueError(FLAT)
        change = (change - change.mean(1, keepdim=True)) * b / (b - 1)  # minus the mean of the rest
        if fold == self.pair[0]:
            forcing = torch.zeros_like(self.signs)
            forcing[:, rows] = change
            self.forcing[self.pair[1]] = forcing * self.chosen
        else:
            # K (K - 1) ordered pairs of folds, h of b rows drawn in both, divided by n = K b
            scale = K * (K - 1) * (b / h) ** 2 / (K * b)
            self.readings = (scale * (self.signs[:, rows] * change).sum(1)).tolist()

    def result(self, level: float = 0.95) -> CrossValCI:
        """The interval, once all K fold models are finished."""
        level, K, n = check_level(level), self.split.K, self.split.n_units
        table = [self.losses[self.row_fold == k] for k in range(K)]
        missing = [k for k, losses in enumerate(table) if np.isnan(losses).any()]
        if missing:
            raise RuntimeError(f"no held-out losses yet of the folds {missing}")
        score, D = float(np.mean(table)), float(np.mean([x.var(ddof=1) for x in table]))
        usual = float(norm.isf((1 - level) / 2)) * math.sqrt(D / n)
        ratio = noise = math.nan
        if D > 0:
            ratio = float(np.mean(self.readings)) / D
        if self.rounds > 1 and D > 0:
            noise = float(np.std(self.readings, ddof=1)) / math.sqrt(self.rounds) / D
        half = usual * math.sqrt(min(max(1 + ratio, 1), self.limit)) if D > 0 else 0.0
        bar = {"estimate": score, "low": score - half, "high": score + half, "half": half,
               "conventional_half": usual, "ratio": ratio, "noise_sd": noise,
               "branch": "studentized" if D > 0 else "undetermined"}
        notes = [] if D > 0 else [NO_SPREAD.split(";")[0]]
        if noise > CLEAR:
            notes.append(f"the {self.rounds} readings of the covariance differ (noise_sd "
                         f"{noise:.2f}); use more rounds or rows (h={self.h})")
        if self.rounds == 1 and D > 0:
            notes.append("one reading does not show its own noise; two rounds or more do")
        if ratio > self.limit - 1:
            notes.append("the reading was above the largest possible value; the interval is "
                         f"{self.limit**0.5:.2f} times the usual one")
        if D == 0:
            warnings.warn(notes[0], RuntimeWarning, stacklevel=2)
        return loss_result(bar, self.losses.copy(), self.split, level=level, limit=self.limit,
                           method="streaming", extra_fits=0, notes=notes)


class _Plain:
    """A fold model that is only scored."""

    def __init__(self, probe, model):
        self.probe, self.model, self.steps = probe, model, 0

    def finish(self, batch, size, chunk):
        values = []
        with torch.no_grad(), _evaluating(self.model):
            for start in range(0, size, chunk):
                stop = min(start + chunk, size)
                rows = _rows_of(batch, size, slice(start, stop))
                values.append(_one_per_row(self.probe.score(self.model, *rows), stop - start))
        return torch.cat(values), []
