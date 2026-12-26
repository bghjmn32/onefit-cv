"""Unit tests of cvprobe.  They need torch and pytest, and do not depend on each other.

Reference values come from formulas, from training loops written here, or from ``torch.optim``.
Where a test only compares two parts of cvprobe with each other, it says so.
"""

# ruff: noqa: B023  (closures made in a loop are used in the same iteration)
import collections
import dataclasses
import io
import itertools
import math
import re
import runpy
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")

from torch.func import grad, jvp  # noqa: E402
from torch.nn.functional import binary_cross_entropy_with_logits as bce  # noqa: E402
from torch.utils._pytree import tree_leaves  # noqa: E402

from cvtrace import cvprobe  # noqa: E402
from cvtrace.cvprobe import (  # noqa: E402
    CVProbe,
    Optimizer,
    PairedProbe,
    adam,
    compare,
    covariance_cap,
    sgd,
    tree_map,
    zero_one,
)

F32, F64 = torch.float32, torch.float64
same = torch.testing.assert_close
EXAMPLE = Path(__file__).parents[1] / "benchmarks" / "cvprobe_example.py"


# ------------------------------------------------------------------------------------- helpers
def net(p, x):
    return torch.tanh(x @ p["W"].T) @ p["v"]


def loss(p, x, y):
    return bce(net(p, x), y, reduction="none")


def brier(p, x, y):
    return (torch.sigmoid(net(p, x)) - y) ** 2


def margin(p, x, y):
    return (2 * y - 1) * net(p, x)


def problem(n=60, d=6, width=5, seed=0, signal=2.0, dtype=F64):
    g = torch.Generator().manual_seed(seed)
    X = torch.randn(n, d, generator=g, dtype=F64)
    y = (torch.rand(n, generator=g, dtype=F64) < torch.sigmoid(signal * X[:, 0])).to(F64)
    p = {
        "W": torch.randn(width, d, generator=g, dtype=F64) / d**0.5,
        "v": torch.randn(width, generator=g, dtype=F64) / 2,
    }
    return X.to(dtype), y.to(dtype), {name: a.to(dtype) for name, a in p.items()}


def small_probe(optimizer=None, steps=5, score=brier, **options):
    X, y, p = problem()
    return CVProbe(p, loss, score, optimizer or sgd(0.5), X, y, steps, **options)


def minibatches(n, K, batch, epochs, seed=0):
    g, b = torch.Generator().manual_seed(seed), n // K
    L, rows = n - b, torch.arange(n)
    order = [
        torch.cat([rows[rows // b != k][torch.randperm(L, generator=g)] for _ in range(epochs)])
        for k in range(K)
    ]
    weight = torch.full((batch,), 1 / batch, dtype=F64)
    return lambda k, t: (order[k][t * batch : (t + 1) * batch], weight), epochs * L // batch


def relative(a, b):
    return float((a - b).abs().max() / b.abs().max())


def unit(n, j):
    one = torch.zeros(n, dtype=F64)
    one[j] = 1
    return one


def line(p, x, y):
    return p * x


def toy(score=line, x=(-1.0, 1.0, -1.0, 1.0), start=1.0, optimizer=None, dtype=F64, **options):
    """Two folds of two rows, one step of size 1 on the loss ``-p x``.

    Both training means are 0, so both models are ``start``; deleting row ``j`` gives
    ``start - x_j / 2``.  With the score ``p x`` and x = -1, 1, -1, 1: D = 2, and every product of
    two readings gives C = 2, whatever is drawn.
    """
    x = torch.tensor(x, dtype=dtype)
    return CVProbe(
        x.new_tensor(start), lambda p, x, y: -p * x, score, optimizer or sgd(1.0), x,
        torch.zeros_like(x), 1, 2, **options,
    )  # fmt: skip


OPTIMIZERS = {
    "gd": sgd(0.7),
    "momentum and decay": sgd(0.3, 0.9, 0.01),
    "schedule": sgd(lambda t: 0.5 / (1 + t), 0.5),
    "adam": adam(0.05),
}


# ---------------------------------------------------------- the table of deletions, without cvprobe
class Linear:
    """Losses ``-y <x, p>`` and scores ``y + <A x, p>``: nothing in it is an approximation.

    Batches repeat rows and weigh them unequally.  ``table`` trains with plain loops, once for every
    deletion, and returns the centred changes of the scores.
    """

    def __init__(self, K, b, seed, rate, steps=2):
        g = torch.Generator().manual_seed(100 + seed)
        n = K * b
        data = torch.Generator().manual_seed(1)
        self.K, self.b, self.n, self.rate, self.steps = K, b, n, rate, steps
        self.X = torch.randn(n, 3, generator=data, dtype=F64)
        self.y = torch.randn(n, generator=data, dtype=F64)
        self.A = torch.randn(3, 3, generator=g, dtype=F64)
        self.start = torch.randn(3, generator=g, dtype=F64)
        self.batch = {}
        for k in range(K):
            rows = [r for r in range(n) if r // b != k]
            for t in range(steps):
                picked = torch.tensor(rows + [rows[t], rows[-1]])  # two rows occur twice
                self.batch[k, t] = picked, torch.rand(len(picked), generator=g, dtype=F64)

    def probe(self, **options):
        return CVProbe(
            self.start, lambda p, x, y: -y * (x @ p), lambda p, x, y: y + (x @ self.A.T) @ p,
            sgd(self.rate), self.X, self.y, self.steps, self.K,
            batches=lambda k, t: self.batch[k, t], **options,
        )  # fmt: skip

    def scores(self, k, drop=None):
        p = self.start.clone()
        for t in range(self.steps):
            for r, w in zip(*(a.tolist() for a in self.batch[k, t]), strict=True):
                if r != drop:
                    p += self.rate * w * self.y[r] * self.X[r]
        own = slice(k * self.b, (k + 1) * self.b)
        return self.y[own] + self.X[own] @ self.A.T @ p

    def table(self):
        M = torch.zeros(self.n, self.n, dtype=F64)
        for k in range(self.K):
            for j in range(self.n):
                if j // self.b != k:
                    d = self.scores(k) - self.scores(k, j)
                    M[k * self.b : (k + 1) * self.b, j] = (d - d.mean()) * self.b / (self.b - 1)
        return M


def over_all_draws(probes, h, monkeypatch, estimate):
    """Mean of ``estimate()`` over all choices of ``h`` sources and their signs in every fold."""
    b, K = probes[0].b, probes[0].K
    choices = [
        (torch.tensor(rows), torch.tensor(signs, dtype=F64))
        for rows in itertools.combinations(range(b), h)
        for signs in itertools.product((1.0, -1.0), repeat=h)
    ]
    found = []
    for drawn in itertools.product(choices, repeat=K):
        waiting, closed = [], [True]

        def sources(fold, h, drawn=drawn, waiting=waiting, closed=closed):
            if closed[0]:  # the first call after a draw of signs begins a new block
                waiting.clear()
            closed[0] = False
            waiting.append(fold)
            return probes[0].rows[fold][drawn[fold][0]]

        def signs(h, drawn=drawn, waiting=waiting, closed=closed):
            closed[0] = True
            return drawn[waiting.pop(0)][1]

        for probe in probes:
            monkeypatch.setattr(probe, "_draw_sources", sources)
            monkeypatch.setattr(probe, "_draw_signs", signs)
            monkeypatch.setattr(probe, "_draw_cycle", lambda: list(range(K)))  # K <= 3: all pairs
        found.append(estimate())
    return torch.tensor(found, dtype=F64).mean(0)


@pytest.mark.parametrize("K, b, h", [(2, 2, 1), (2, 2, 2), (2, 3, 1), (2, 3, 3), (2, 4, 1),
                                     (3, 2, 1), (3, 2, 2)])  # fmt: skip
def test_every_mode_averages_to_the_table_of_deletions(K, b, h, monkeypatch):
    """One procedure and a difference, joint runs and records, against plain loops."""
    first, second = Linear(K, b, 0, 0.5), Linear(K, b, 1, 0.2)
    A, B = first.table(), second.table()
    truth = [float((M * M.T).sum()) / (K * b) for M in (A, A - B)]
    a, z = first.probe(), second.probe()
    pair = PairedProbe(a, z)
    same(a.losses.flatten(), torch.cat([first.scores(k) for k in range(K)]))
    assert a.refit_cross_term(b) == pytest.approx(truth[0], rel=1e-10)
    assert pair.refit_cross_term(b) == pytest.approx(truth[1], rel=1e-10)

    def estimates():
        out = []
        for mode in ("pairs", "ring", "pooled"):
            out += [sum(p.cross_term(h, 1, mode)) for p in (a, pair)]
        for mode in ("pairs", "pooled"):
            one, two = (p.record(0, h=h, rounds=1, check=0, mode=mode) for p in (a, z))
            out += [compare(one).C_raw, compare(one, two).C_raw]
        return out

    mean = over_all_draws([a, z, pair], h, monkeypatch, estimates)
    same(mean, torch.tensor(truth * 5, dtype=F64), rtol=1e-9, atol=1e-12)


def test_a_record_of_pairs_is_the_formula_of_the_theorem():
    """b^2 / (h^2 n) sum_(k != l) sum_(i in A_k) (sum_j s_j d_ij)(sum_j s_j d_ji), term by term.

    One set A_k of sources per fold and one sign per source; the curvature leaves out A_l alone.
    Every d_ij is a forward pass of its own; the record gets there with one pass each way per pair.
    """
    n, K, b, h = 60, 5, 12, 3
    probe = small_probe(sgd(0.4, 0.5), 6)
    record = probe.record(11, h=h, rounds=1, check=0)
    probe._prepare(11)
    sources, signs = probe._draw_design(h)
    d = torch.zeros(n, n, dtype=F64)
    for l in range(K):  # noqa: E741
        for j in sources[l].tolist():
            for k in range(K):
                if k != l:
                    x = probe.forward(k, unit(n, j), probe._mark(sources[l]))[0]
                    d[probe.rows[k], j] = (x - x.mean()) * b / (b - 1)
    total = 0.0
    for k, ell in itertools.permutations(range(K), 2):
        for i in sources[k].tolist():
            j = sources[ell]
            total += float((d[i, j] @ signs[j]) * (d[j, i] @ signs[j]))
    assert compare(record).C_raw == pytest.approx(b**2 / (h**2 * n) * total, rel=1e-9)


# ------------------------------------------------------------ training and its derivative
@pytest.mark.parametrize("name", ["sgd", "adam"])
def test_training_is_that_of_torch_optim(name):
    """Every step, with a schedule, momentum, decay and weighted mini-batches; and a refit."""
    X, y, p = problem()
    batches, steps = minibatches(60, 5, 12, 2)

    def rate(t):
        return (0.3 if name == "sgd" else 0.02) / (1 + t)

    ours = sgd(rate, 0.9, 0.01) if name == "sgd" else adam(rate, 0.8, 0.95, 1e-3)
    probe = CVProbe(p, loss, brier, ours, X, y, steps, batches=batches)
    for fold, drop in ((0, None), (3, 5)):
        theirs = {key: value.clone().requires_grad_() for key, value in p.items()}
        if name == "sgd":
            optimizer = torch.optim.SGD(theirs.values(), 1.0, momentum=0.9, weight_decay=0.01)
        else:
            optimizer = torch.optim.Adam(theirs.values(), 1.0, betas=(0.8, 0.95), eps=1e-3)
        for t in range(steps):
            params, _, grads = probe._state(fold, t)
            if drop is None:
                same(params, {k: v.detach() for k, v in theirs.items()}, rtol=1e-11, atol=1e-13)
            rows, w = batches(fold, t)
            w = w if drop is None else w * (rows != drop)
            optimizer.param_groups[0]["lr"] = rate(t)
            optimizer.zero_grad()
            (w * loss(theirs, X[rows], y[rows])).sum().backward()
            if drop is None and grads is not None:
                same(grads, {k: v.grad for k, v in theirs.items()}, rtol=1e-11, atol=1e-13)
            optimizer.step()
        final = {k: v.detach() for k, v in theirs.items()}
        same(probe.refit(fold, drop), final, rtol=1e-11, atol=1e-13)
        if drop is None:
            same(probe.losses[fold], brier(final, X[:12], y[:12]), rtol=1e-11, atol=1e-13)


@pytest.mark.parametrize("smoothing", [0.0, 0.1])
def test_derivative_of_the_first_adam_step(smoothing):
    """By hand, for tiny and large gradients, and with smoothing also for zero."""
    g = torch.tensor([0.01, -0.2, 0.7] + [0.0] * (smoothing > 0), dtype=F64)
    eps, eta, z = 1e-4, 0.3, torch.zeros_like(g)
    opt = adam(eta, eps=eps, smoothing=smoothing)
    same(opt.update(z, (z, z), g, 0)[0], -eta * g / (g.abs() + eps))
    _, (dp, (dm, dv)) = jvp(lambda q: opt.smooth_update(z, (z, z), q, 0), (g,), (z + 1,))
    A = smoothing**2 * g.square().mean() + eps**2  # the mean counts as a constant
    exact, smooth = -eta * eps / (g.abs() + eps) ** 2, -eta * A / (g.square() + A) ** 1.5
    expected = smooth if smoothing else exact
    same(dp, expected)
    same(dm, 0.1 + z)
    same(dv, 0.002 * g)


def test_derivative_of_a_later_adam_step_without_smoothing():
    """Against central differences of the training step itself."""
    g = torch.Generator().manual_seed(0)
    p, m, v, q, *moves = torch.randn(8, 5, generator=g, dtype=F64)
    v, moves[2] = v.square() + 0.1, moves[2] / 10
    opt = adam(0.1, eps=1e-3, smoothing=0.0)

    def step(s):
        a, b, c, d = (x + s * u for x, u in zip((p, m, v, q), moves, strict=True))
        return opt.update(a, (b, c), d, 3)

    exact = jvp(
        lambda p, m, v, q: opt.smooth_update(p, (m, v), q, 3), (p, m, v, q), tuple(moves)
    )[1]
    numeric = tree_map(lambda a, b: (a - b) / 2e-5, step(1e-5), step(-1e-5))
    same(tree_leaves(exact), tree_leaves(numeric), rtol=1e-6, atol=1e-8)


# -------------------------------------------------------------------------- the two recursions
def test_deletion_is_exact_for_least_squares():
    """With gradients linear in the parameters, removing one row is not an approximation."""
    X, y, _ = problem()
    batches, steps = minibatches(60, 5, 12, 4)
    probe = CVProbe(
        torch.zeros(6, dtype=F64), lambda p, x, y: (x @ p - y) ** 2 / 2, lambda p, x, y: x @ p,
        sgd(0.1, 0.9, 0.02), X, y, steps, batches=batches,
    )  # fmt: skip
    for fold, j in ((0, 30), (3, 5)):
        one, removed = unit(60, j), unit(60, j).bool()
        change, shift = probe.forward(fold, one, removed)
        without = probe.refit(fold, drop=j)
        assert relative(shift, probe.refit(fold) - without) < 1e-11
        rows = probe.rows[fold]
        assert relative(change, probe.losses[fold] - X[rows] @ without) < 1e-11
        weights = torch.randn(12, generator=torch.Generator().manual_seed(j), dtype=F64)
        true = float(weights @ (probe.losses[fold] - X[rows] @ without))  # the reverse pass as well
        assert float(probe.reverse(fold, weights, removed)[j]) == pytest.approx(true, rel=1e-10)


@pytest.mark.parametrize("name", OPTIMIZERS)
def test_reverse_is_the_adjoint_of_forward(name):
    """Compares the two passes with each other; that both are right is tested against refits."""
    X, y, p = problem()
    batches, steps = minibatches(60, 5, 12, 4)
    probe = CVProbe(p, loss, brier, OPTIMIZERS[name], X, y, steps, batches=batches, chunk=5)
    g = torch.Generator().manual_seed(1)
    removed = torch.zeros(60, dtype=torch.bool)
    removed[14:19] = True
    signs = torch.randn(60, generator=g, dtype=F64) * removed
    weights = torch.randn(12, generator=g, dtype=F64)
    left = weights @ probe.forward(0, signs, removed)[0]
    right = signs @ probe.reverse(0, weights, removed)
    assert math.isclose(left, right, rel_tol=1e-10)


def test_shortcuts_of_linear_updates_change_nothing():
    """``adjoint`` is optional: a user-defined optimizer needs only ``init`` and ``update``."""
    short = sgd(0.3, 0.9, 0.01)
    plain = Optimizer(short.init, short.update)
    a, b = (small_probe(o, 9).cross_term(4, 1) for o in (short, plain))
    assert a == pytest.approx(b, rel=1e-10)


def test_dropout_is_reproduced_by_refits():
    X, y, p = problem()

    def noisy(q, x, y, fold, t, rows):
        g = torch.Generator().manual_seed(1000 * fold + t)
        keep = (torch.rand(60, 5, generator=g, dtype=F64) < 0.7)[rows] / 0.7
        return bce((torch.tanh(x @ q["W"].T) * keep) @ q["v"], y, reduction="none")

    probe = CVProbe(p, noisy, brier, sgd(0.2), X, y, 20, stochastic=True)
    again = probe.refit(2)
    assert torch.equal(again["W"], probe._state(2, 20)[0]["W"])
    correlation, slope = probe.check_against_refits(4)
    assert correlation > 0.9 and 0.75 < slope < 1.3


def test_growth_is_at_most_one_while_every_step_contracts():
    """Quadratic losses, momentum and a schedule with steps of size zero.

    A row that enters while the step size is zero still moves the parameters later, through the
    momentum; the size of the forcing must count it, or the ratio is far above 1 for no reason.
    """
    g = torch.Generator().manual_seed(0)
    X = torch.randn(20, 1, generator=g, dtype=F64)

    def batches(k, t):
        rows = torch.tensor([r for r in range(20) if r // 10 != k])
        return rows[[t % 10, (t + 5) % 10]], torch.tensor([0.5, 0.5], dtype=F64)

    for momentum, rate in ((0.0, 0.5), (0.9, lambda t: 0.3 * (t % 2)), (0.9, 0.05)):
        probe = CVProbe(
            torch.zeros(1, dtype=F64), lambda p, x, y: ((p - x) ** 2).sum(1) / 2,
            lambda p, x, y: (x * p).sum(1), sgd(rate, momentum), X, X[:, 0], 8, 2, batches=batches,
        )  # fmt: skip
        probe.cross_term(3, 4)
        assert len(probe._growth) == 4 and 0.05 < max(probe._growth) <= 1 + 1e-12
    for momentum in (1.0, -0.1, math.nan, 1.5):
        with pytest.raises(ValueError, match="momentum"):
            sgd(0.1, momentum)


# --------------------------------------------- wrong derivatives, mixed rows, wrong optimizers
def silent(context):
    """The score ``p x`` and the loss ``-p x``, computed where a derivative gets lost."""

    def score(p, x, y):
        with context():
            return p * x

    return score, lambda p, x, y: -score(p, x, y)


@pytest.mark.parametrize("context", [torch.no_grad, torch.inference_mode])
def test_a_function_without_a_derivative_is_refused(context):
    """The forward pass survives ``no_grad``, the reverse pass does not: C was 0 instead of 2, and
    the comparison with refits, which looks at the forward pass only, was perfect."""
    score, training = silent(context)
    with pytest.raises(ValueError, match="derivative of the score is wrong"):
        toy(score)
    x = torch.tensor([-1.0, 1.0, 1.0, 1.0], dtype=F64)
    with pytest.raises(ValueError, match="derivative of the loss is wrong"):
        CVProbe(torch.ones((), dtype=F64), training, line, sgd(1.0), x, x, 1, 2)


def test_detach_in_a_training_loss_is_refused():
    X, y, p = problem()

    def weighted(q, x, y):  # a focal loss whose weight counts as a constant
        plain = loss(q, x, y)
        return (1 - torch.exp(-plain)).detach() * plain

    with pytest.raises(ValueError, match="derivative of the loss is wrong"):
        CVProbe(p, weighted, brier, sgd(0.5), X, y, 5)

    def own_derivative(q, x, y):  # a score may choose its derivative, as zero_one does
        hard = (margin(q, x, y) <= 0).to(F64)
        soft = brier(q, x, y)
        return hard + soft - soft.detach()

    CVProbe(p, loss, own_derivative, sgd(0.5), X, y, 5)


def test_a_wrong_reverse_pass_raises_the_alarm(monkeypatch):
    """The self-check compares both passes with each other, for the score that is estimated."""
    for score in (brier, zero_one(margin, 5.0)):
        probe = small_probe(score=score)
        assert probe.run(rounds=1).adjoint_error < 1e-9
        right = probe.reverse
        monkeypatch.setattr(probe, "reverse", lambda *a, right=right: 0.9 * right(*a))
        r = probe.run(rounds=1)
        assert r.adjoint_error == pytest.approx(0.1) and any("disagree" in w for w in r.warnings)
        assert any("disagree" in w for w in compare(probe.record(1, rounds=1)).warnings)
        assert probe.run(rounds=1, fallback="bound").method == "bound"


def test_losses_that_mix_rows_are_refused():
    """Also when it shows only later in training, only in the derivative, or in one small row."""
    X, y, p = problem()

    def normalised(q, x, y):  # like batch normalisation
        h = torch.tanh(x @ q["W"].T)
        return bce((h - h.mean(0)) @ q["v"], y, reduction="none")

    noise = torch.Generator().manual_seed(0)

    def unseeded(q, x, y):
        return loss(q, x, y) * (1 + torch.rand(len(x), generator=noise, dtype=F64))

    for wrong in (normalised, unseeded):
        with pytest.raises(ValueError, match="depends on other rows"):
            CVProbe(p, wrong, brier, sgd(0.5), X, y, 5)
    with pytest.raises(ValueError, match="depends on other rows"):
        small_probe(score=lambda q, x, y: brier(q, x, y) - brier(q, x, y).mean())

    x = torch.tensor([-1.0, 1.0, -1.0, 1.0], dtype=F64)

    def later(p, x, y, k, t, rows):  # both kinds of batches give the loss 0 at p = 0
        return -p * (x if t == 0 else (x - x.mean()) ** 2)

    with pytest.raises(ValueError, match="depends on other rows"):
        CVProbe(x.new_tensor(0.0), later, line, sgd(1.0), x, x, 2, 2, stochastic=True)

    def outlier(q, x, y):  # one loss is a million times larger than the error of the others
        return loss(q, x, y) + 1e-2 * loss(q, x, y).mean() + 1e6 * (x[:, 1] > X[:, 1].max() - 1e-9)

    with pytest.raises(ValueError, match="depends on other rows"):
        CVProbe(p, outlier, brier, sgd(0.5), X, y, 5)


def test_every_output_must_be_one_number_per_row():
    X, y, p = problem()

    def late(q, x, y, fold, t, rows):  # right at the first step
        return loss(q, x, y) if t < 1 else loss(q, x, y).mean()

    with pytest.raises(ValueError, match="one number per row"):
        CVProbe(p, late, brier, sgd(0.5), X, y, 5, stochastic=True)
    for score in (lambda q, x, y: brier(q, x, y).float(), lambda q, x, y: brier(q, x, y)[:, None],
                  lambda q, x, y: margin(q, x, y) <= 0):  # fmt: skip
        with pytest.raises(ValueError, match="one number per row"):
            CVProbe(p, loss, score, sgd(0.5), X, y, 5)


@pytest.mark.parametrize("chunk", [1, 7])
def test_no_call_sees_more_rows_than_chunk(chunk):
    X, y, p = problem(30)
    seen = []

    def watched(function):
        return lambda q, x, y: seen.append(len(x)) or function(q, x, y)

    probe = CVProbe(p, watched(loss), zero_one(watched(margin)), sgd(0.5), X, y, 3, chunk=chunk)
    probe.run(rounds=1)
    compare(probe.record(1, rounds=1))
    assert max(seen) == min(chunk, 24)


def test_ordinary_architectures_are_not_refused():
    """The checks above in float32: kinks, several outputs, layer norm, convolution, attention."""
    X, y, _ = problem(60, 12, dtype=F32)
    g = torch.Generator().manual_seed(3)
    classes = torch.randint(0, 3, (60,), generator=g)
    F = torch.nn.functional

    def layers(q, x, activation):
        return activation(activation(x @ q[0].T + q[1]) @ q[2].T) @ q[3].T

    def convolution(q, x):
        return F.conv1d(torch.relu(F.conv1d(x[:, None], q[0].view(16, 1, 12)[:, :, :3])),
                        q[2][:3, :, None]).mean(2)  # fmt: skip

    def attention(q, x):
        z = F.layer_norm(x.view(-1, 3, 4) @ q[0][:4, :4], (4,))
        return (torch.softmax(z @ z.transpose(1, 2), -1) @ z).mean(1) @ q[2][:3, :4].T

    def hinge(f, y):
        true = f.gather(1, y[:, None])
        return (1 + f - true).clamp_min(0).sum(1) - 1

    nets = {
        "relu": lambda q, x: layers(q, x, torch.relu), "gelu": lambda q, x: layers(q, x, F.gelu),
        "leaky": lambda q, x: layers(q, x, F.leaky_relu), "conv": convolution,
        "attention": attention,
    }  # fmt: skip
    for name, f in nets.items():
        shapes = (16, 12), (16,), (16, 16), (3, 16)
        q = [torch.randn(s, generator=g) / s[-1] ** 0.5 for s in shapes]
        for training in (lambda f, y: F.cross_entropy(f, y, reduction="none"), hinge):

            def each(q, x, y, f=f, training=training):
                return training(f(q, x), y)

            for optimizer in (sgd(0.2, 0.9), adam(0.01)):
                CVProbe(q, each, each, optimizer, X, classes, 12, chunk=20), name


def test_wrong_shortcuts_of_an_optimizer_are_refused():
    X, y, p = problem(20)
    s = sgd(0.5, 0.9)

    def shifted(params, state, grads, t):
        params, state = s.update(params, state, grads, t)
        return {name: value + 0.1 for name, value in params.items()}, state

    def clipped(params, state, grads, t):
        return s.update(params, state, tree_map(lambda g: g.clamp(-1e-3, 1e-3), grads), t)

    def transposed_wrongly(params, state, t):
        params, state, grads = s.adjoint(params, state, t)
        return params, state, tree_map(torch.neg, grads)

    def cubic(params, state, grads, t):
        return s.update(params, state, tree_map(lambda g: g**3, grads), t)

    for wrong in (
        Optimizer(s.init, shifted, None, s.adjoint), s._replace(update=clipped),
        s._replace(adjoint=transposed_wrongly), Optimizer(s.init, cubic, None, s.adjoint),
    ):  # fmt: skip
        with pytest.raises(ValueError, match="linear"):
            CVProbe(p, loss, brier, wrong, X, y, 3)
    CVProbe(p, loss, brier, Optimizer(s.init, shifted), X, y, 3).run()


def test_clipped_gradient_with_custom_optimizer():
    base = sgd(0.5, momentum=0.5)

    def update(params, state, grads, t):
        norm = torch.sqrt(sum((g**2).sum() for g in tree_leaves(grads)))
        grads = tree_map(lambda g: g / torch.clamp(norm / 0.05, min=1.0), grads)
        return base.update(params, state, grads, t)

    probe = small_probe(Optimizer(base.init, update), 12)
    plain = small_probe(base, 12)
    assert relative(probe.refit(0)["W"], plain.refit(0)["W"]) > 0.01  # it does clip
    r = probe.run(check=4)
    assert r.pair_correlation > 0.95 and 0.8 < r.pair_slope < 1.25 and r.adjoint_error < 1e-9


# ---------------------------------------------------------------- parameters, data, arithmetic
def test_parameters_that_would_not_be_trained_as_meant_are_refused():
    X, y, p = problem()
    W, v = p["W"], p["v"]
    module = torch.nn.Linear(6, 5, bias=False, dtype=F64).requires_grad_(False)
    for wrong, message in (
        ({"W": W, "v": v, "again": v}, "share memory"),
        ({"W": W, "v": W[:, 0]}, "share memory"),
        ({"W": W, "v": torch.nn.Parameter(v.clone(), requires_grad=False)}, "requires_grad=False"),
        ({"W": W.clone().requires_grad_(), "v": v}, "requires_grad=False"),
        ({"W": module.weight, "v": v}, "requires_grad=False"),
        ({"W": 2 * W.clone().requires_grad_(), "v": v.clone().requires_grad_()}, "computed from"),
        ({"W": W, "v": v.float()}, "float32"),
        ({"W": W.half(), "v": v.half()}, "float32"),
        ({"W": W, "v": 1.0}, "tensors"),
        ({}, "tensors"),
    ):
        for given in (wrong, lambda k, wrong=wrong: wrong):
            with pytest.raises(ValueError, match=message):
                CVProbe(given, loss, brier, sgd(0.5), X, y, 3)
    module = torch.nn.Linear(6, 1, dtype=F64)  # what a user has: the parameters of a module

    def call(q, x, y):
        return (torch.func.functional_call(module, q, (x,))[:, 0] - y) ** 2

    probe = CVProbe(dict(module.named_parameters()), call, call, sgd(0.1), X, y, 3)
    assert probe.run(rounds=1).pair_correlation > 0.9


def test_data_changed_after_training_is_noticed():
    pair = PairedProbe(small_probe(), small_probe(sgd(0.1)))
    for probe, data in ((small_probe(), "X"), (small_probe(), "y"), (pair, "X")):
        r = probe.record(0, rounds=1, check=0)
        victim = getattr(probe, "probes", (probe,))[-1]
        getattr(victim, data).mul_(0.5)
        one = unit(60, 20)
        for entry in (
            probe.run, probe.cross_term, probe.refit_cross_term, probe.check_against_refits,
            lambda: probe.record(0), lambda: probe.refit(0), lambda: probe.refit(0, 20),
            lambda: probe.forward(0, one, one.bool()),
            lambda: probe.reverse(0, torch.ones(12, dtype=F64), one.bool()),
        ):  # fmt: skip
            with pytest.raises(RuntimeError, match="changed in place"):
                entry()
        assert compare(r).D > 0  # a record does not depend on the data any more


def test_altered_arithmetic_is_refused():
    """Under autocast the first run would be rounded otherwise than every later pass."""
    x = torch.full((4, 1), 1.001)

    def product(p, x, y):
        return -(x @ p).flatten()

    def make():
        return CVProbe(torch.zeros(1, 1), product, product, sgd(1.0), x, torch.zeros(4), 1, 2)

    good = make()
    for context in (torch.autocast("cpu", dtype=torch.bfloat16), torch.inference_mode()):
        with context, pytest.raises(RuntimeError, match="autocast and inference mode"):
            make()
        with context, pytest.raises(RuntimeError, match="autocast and inference mode"):
            good.run()
    with torch.no_grad():  # harmless around everything: derivatives are taken inside
        assert toy().run(check=0).C_raw == pytest.approx(2)


def test_nothing_is_made_on_the_default_device():
    """A tensor on the device ``meta`` has no numbers: one made there by mistake is an error."""
    X, y, p = problem()

    def everything():
        one, two = (CVProbe(p, loss, brier, opt, X, y, 4) for opt in (sgd(0.5, 0.9), adam(0.05)))
        records = [
            {key: a.numpy() if torch.is_tensor(a) else a for key, a in part.items()}
            for part in (one.record(1, rows=list(range(60))), two.record(1, rows=list(range(60))))
        ]
        results = one.run(), PairedProbe(one, two).run(h=2), compare(*records)
        return repr([*results, one.refit_cross_term(2), one.run(check=0, fallback=2)])

    expected = everything()
    with torch.device("meta"):
        assert everything() == expected


# ------------------------------------------- units, rows and cancellation leave the result alone
@pytest.mark.parametrize("dtype, scale", [(F32, 1.0), (F32, 1e-24), (F32, 1e20), (F64, 1e-100),
                                          (F64, 1e100)])  # fmt: skip
def test_the_unit_of_the_score_does_not_matter(dtype, scale):
    """In float32 the products of two readings, 1e-48 or 1e40, do not fit."""
    probe = toy(lambda p, x, y: scale * p * x, dtype=dtype)
    r = probe.run(h=1, rounds=2, mode="pooled")
    pairs = probe.run(h=1, rounds=2)
    records = [compare(probe.record(0, h=1, rounds=2, mode=mode)) for mode in ("pairs", "pooled")]
    for q in (r, pairs, *records):
        assert q.D == pytest.approx(2 * scale**2) and q.C_raw / q.D == pytest.approx(1)
        assert q.se == pytest.approx(scale) and q.method != "bound" and q.warnings == ()
        assert (q.pair_correlation, q.pair_slope) == (pytest.approx(1), pytest.approx(1))
    plain = toy(dtype=dtype).run(check=0)
    assert r.effective_errors == plain.effective_errors
    assert r.effective_tails == plain.effective_tails


def test_a_large_common_part_does_not_hide_a_difference():
    """Losses 1e8 and -1 or 1 in float32: their difference must not be rounded to float32."""
    a = toy(lambda p, x, y: 1e8 + 0 * p * x, dtype=F32)
    b = toy(dtype=F32)
    for r in (
        PairedProbe(a, b).run(check=0, mode="pooled"),
        compare(a.record(0, check=0), b.record(0, check=0)),
    ):
        assert (r.D, r.C_raw, r.se) == (pytest.approx(2), pytest.approx(2), pytest.approx(1))


@pytest.mark.parametrize("scale", [1.0, 1e60, 1e-60, 1e100, 1e-100, -3.0])
@pytest.mark.parametrize("shift", [0.0, 2.0])
def test_effective_errors(scale, shift):
    """n / skewness^2 and n / excess kurtosis, by hand, in any unit and with any zero point."""

    def count(values):
        x = torch.tensor(values, dtype=F64)
        return cvprobe._effective_errors((scale * (x + shift)).view(2, -1))

    n = 40
    q = 1 / n - 1 / n**2  # one error among n: skewness^2 = 1 / q - 4, excess kurtosis = 1 / q - 6
    assert count([1.0] + [0.0] * (n - 1)) == pytest.approx((n / (1 / q - 4), n / (1 / q - 6)))
    skewness, kurtosis = count([1.0, -1.0] + [0.0] * (n - 2))  # symmetric, with kurtosis n / 2
    assert skewness > 1e6 and kurtosis == pytest.approx(n / (n / 2 - 3))
    assert min(count([1.0, -1.0] * (n // 2))) > 1e6  # lighter tails than the normal distribution
    assert count([1.0] * n) == (0, 0)


def test_agreement_does_not_depend_on_the_unit():
    x = torch.randn(9, generator=torch.Generator().manual_seed(0), dtype=F64)
    z = 1.25 * x + 0.1
    expected = float(x @ z / (x.norm() * z.norm())), float(x @ z / (z @ z))
    for a, b in ((1.0, 1.0), (1e160, 1e160), (1e-170, 1e-170), (1e200, 1e-100)):
        found = cvprobe._agreement(a * x, b * z, 0.0)
        assert found == (pytest.approx(expected[0]), pytest.approx(expected[1] * (a / b)))
        assert float(cvprobe._norm([a * x, a * z])) == pytest.approx(
            a * float(torch.cat([x, z]).norm())
        )
    zero = 0 * x
    assert cvprobe._agreement(x, zero, 0.0) == cvprobe._agreement(zero, x, 0.0) == (0, 0)
    assert all(math.isnan(v) for v in cvprobe._agreement(1e-9 * x, 1e-9 * z, 1e-6))
    assert cvprobe._agreement(x * math.inf, z, 1e-6) == (0, 0)


def test_the_worst_deletion_is_reported():
    """Three good rows with large effects must not hide a bad one."""
    x = torch.randn(4, 12, generator=torch.Generator().manual_seed(0), dtype=F64)
    true = x.clone()
    true[3] *= -1e-3  # small, and of the wrong sign
    assert cvprobe._worst(x, true, [0.0] * 4)[1] < 0
    assert cvprobe._worst(x[:3], true[:3], [0.0] * 3) == (pytest.approx(1), pytest.approx(1))
    assert cvprobe._worst(x, true, [0.0, 0.0, 0.0, 1e9]) == (pytest.approx(1), pytest.approx(1))
    assert all(math.isnan(v) for v in cvprobe._worst(x[:0], true[:0], []))


def test_losses_too_large_or_too_small_for_double_precision():
    for scale in (1e200, 1e-200):
        probe = toy(lambda p, x, y, s=scale: s * p * x)
        for entry in (probe.run, lambda p=probe: compare(p.record(0))):
            if np.finfo(np.longdouble).maxexp > np.finfo(float).maxexp:
                result = entry()
                assert result.se / scale == pytest.approx(1)
                assert result.C_raw / result.D == pytest.approx(1)
            else:
                with pytest.raises(FloatingPointError, match="rescale"):
                    entry()
    flat = toy(lambda p, x, y: x.new_full(x.shape, 1e308) + 0 * p)  # the variance is 0, the sum inf
    with pytest.raises(FloatingPointError, match="rescale"):
        flat.run()


# -------------------------------------------------------------------- which rows belong together
def test_rows_are_recognised_by_their_data():
    """The two rows of every fold exchanged: the labels are all equal, the features are not."""
    a, b = toy(), toy(x=(1.0, -1.0, 1.0, -1.0))
    with pytest.raises(ValueError, match="same rows in the same order"):
        PairedProbe(a, b)
    with pytest.raises(ValueError, match="different rows.*rows="):
        compare(a.record(0, check=0), b.record(0, check=0))
    c = toy(dtype=F32)  # the same numbers in another type are other bytes
    with pytest.raises(ValueError, match="same rows"):
        PairedProbe(a, c)


def test_numbers_of_rows_are_compared_exactly():
    a, wide = small_probe(), problem(60, 9, seed=0)
    X, y, p = wide
    b = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)  # other features: rows= is needed for both
    ids = 2**53 + torch.randperm(60, generator=torch.Generator().manual_seed(0))
    swapped = ids[[1, 0, *range(2, 60)]]
    first, second = a.record(1, rows=ids, check=0), b.record(1, rows=ids, check=0)
    assert compare(first, second).D == PairedProbe(a, b, rows=(ids, ids)).run(check=0).D > 0
    for wrong in (b.record(1, rows=swapped, check=0), b.record(1, check=0)):
        with pytest.raises(ValueError, match="different rows"):
            compare(first, wrong)
    for wrong in ((ids, swapped), (ids, None), None):
        with pytest.raises(ValueError, match="same rows in the same order"):
            PairedProbe(a, b, rows=wrong)
    for wrong in (ids[:59], ids.view(60, 1), ids % 59, ids.double(), torch.ones(60) > 0):
        with pytest.raises(ValueError, match="different integer"):
            a.record(1, rows=wrong)


# -------------------------------------------------------------------------------- the estimate of C
def effects(probe, sources, read):
    """Matrix of ``read(fold, j)``, centred, for all sources ``j`` outside the tested fold."""
    out = torch.zeros(probe.n, probe.n, dtype=F64)
    for k in range(probe.K):
        for j in sources[sources // probe.b != k].tolist():
            out[probe.rows[k], j] = probe._centre(read(k, j))
    return out[sources][:, sources]


@pytest.mark.parametrize("name", ["momentum and decay", "adam"])
@pytest.mark.parametrize("mode", ["pairs", "ring", "pooled"])
def test_random_signs_average_to_the_sum_over_pairs(mode, name, monkeypatch):
    """Averaged over an orthogonal set of signs, C is the pairwise sum computed row by row."""
    n, K = 40, 5
    h, b = 2 if mode == "pooled" else 4, n // K
    X, y, p = problem(n, 5, 4)
    probe = CVProbe(p, loss, brier, OPTIMIZERS[name], X, y, 8, K)
    monkeypatch.setattr(probe, "_draw_sources", lambda fold, h: probe.rows[fold][:h])
    monkeypatch.setattr(probe, "_draw_cycle", lambda: list(range(K)))
    sources = torch.cat([probe.rows[fold][:h] for fold in range(K)])
    fold = sources // b

    def read(k, j):
        removed = torch.zeros(n, dtype=torch.bool)
        removed[sources[fold != k] if mode == "pooled" else sources[fold == j // b]] = True
        return probe.forward(k, unit(n, j), removed)[0]

    block = effects(probe, sources, read)
    if mode == "ring":
        gap = (fold[:, None] - fold[None]).abs()
        block = block * ((gap == 1) | (gap == K - 1)) * math.sqrt((K - 1) / 2)
    exact = float((block * block.T).sum()) * (b / h) ** 2 / n

    size = h * K if mode == "pooled" else h
    basis, total = math.sqrt(size) * torch.eye(size, dtype=F64), 0.0
    for q in range(size):
        parts = iter(basis[q].split(h)) if mode == "pooled" else None
        monkeypatch.setattr(
            probe, "_draw_signs", lambda h, q=q, parts=parts: next(parts) if parts else basis[q]
        )
        total += sum(probe.cross_term(h, 1, mode)) / size
    assert total == pytest.approx(exact, rel=1e-10)


def test_agrees_with_true_deletions():
    """Row by row, and in the sum that defines C."""
    n, b, m = 200, 40, 3
    X, y, p = problem(n, 100, 16, seed=3)
    probe = CVProbe(p, loss, brier, sgd(1.0), X, y, 30)
    sources = torch.cat([rows[:m] for rows in probe.rows])

    def linear(k, j):
        removed = torch.zeros(n, dtype=torch.bool)
        removed[sources[sources // b == j // b]] = True
        return probe.forward(k, unit(n, j), removed)[0]

    def true(k, j):
        return probe.losses[k] - probe._losses_without(k, j)

    a, z = effects(probe, sources, linear), effects(probe, sources, true)
    assert float((a * z).sum() / (a.norm() * z.norm())) > 0.9
    assert float((a * a.T).sum()) == pytest.approx(float((z * z.T).sum()), rel=0.25)


def test_paired_difference():
    """One reading after the other against all refits, then the usual estimate."""
    n = 60
    X, y, p = problem(n, 20, 4)
    a, b = (CVProbe(p, loss, brier, sgd(lr), X, y, 12) for lr in (0.7, 0.2))
    pair = PairedProbe(a, b)
    read = effects(pair, torch.arange(n),
                   lambda k, j: pair.forward(k, unit(n, j), unit(n, j).bool())[0])  # fmt: skip
    true = pair.refit_cross_term(12)
    assert float((read * read.T).sum()) / n == pytest.approx(true, rel=0.02)
    r = pair.run(rounds=8, check=4)
    assert abs(r.C_raw - true) < 4 * r.C_se < true
    assert r.estimate == pytest.approx(float(a.losses.mean() - b.losses.mean()))
    assert r.D == pytest.approx(float((a.losses - b.losses).var(1).mean()))
    assert r.pair_correlation > 0.85 and 0.7 < r.pair_slope < 1.4
    assert (r.n_base_fits, r.n_extra_fits) == (10, 10)
    low, high = r.interval()
    assert (r.p_value() < 0.05) == (low > 0 or high < 0)
    nothing = PairedProbe(a, a).run(check=0)
    assert (nothing.estimate, nothing.se, nothing.p_value()) == (0, 0, 1)


def test_paired_difference_of_error_rates():
    X, y, p = problem(200, 40, 8, seed=6)
    score = zero_one(margin)
    c, d = (CVProbe(p, loss, score, sgd(lr), X, y, 20) for lr in (1.0, 0.3))
    r = PairedProbe(c, d).run()
    assert r.estimate == pytest.approx(float(c.losses.mean() - d.losses.mean()))
    assert r.pair_correlation > 0.9 and r.adjoint_error < 1e-9 and c.score is score


def test_row_order_within_folds_is_irrelevant():
    X, y, p = problem()
    g = torch.Generator().manual_seed(5)
    order = torch.cat([12 * k + torch.randperm(12, generator=g) for k in range(5)])
    a = CVProbe(p, loss, brier, sgd(0.7), X, y, 15)
    b = CVProbe(p, loss, brier, sgd(0.7), X[order], y[order], 15)
    removed = torch.zeros(60, dtype=torch.bool)
    removed[14:19] = True
    signs = torch.randn(60, generator=g, dtype=F64) * removed
    u = a.forward(0, signs, removed)[0]
    v = b.forward(0, signs[order], removed[order])[0]
    assert relative(v, u[order[:12]]) < 1e-11
    assert a.run(check=0).D == pytest.approx(b.run(check=0).D, rel=1e-12)


@pytest.mark.parametrize("name", ["momentum and decay", "adam"])
@pytest.mark.parametrize("options", [{"store_every": 4}, {"store_every": 5, "store_device": "cpu"}])
def test_sparse_storage_changes_nothing(name, options):
    X, y, p = problem()
    full = CVProbe(p, loss, brier, OPTIMIZERS[name], X, y, 17)
    sparse = CVProbe(p, loss, brier, OPTIMIZERS[name], X, y, 17, **options)
    assert sum(s is not None for s in sparse._path[0]) <= 6 < len(full._path[0])
    assert full.cross_term(3, 2) == sparse.cross_term(3, 2)
    # Compared by field: since Python 3.13 results with a nan in the same place are unequal.
    np.testing.assert_equal(dataclasses.asdict(full.run()), dataclasses.asdict(sparse.run()))


# ------------------------------------------------------------------------------- scores and results
def test_zero_one_score():
    X, y, p = problem(200, 40, 8)
    score = zero_one(margin)
    values = score(p, X, y)
    assert set(values.unique().tolist()) <= {0.0, 1.0}
    assert torch.equal(values.bool(), margin(p, X, y) <= 0)
    probe = CVProbe(p, loss, score, sgd(0.5), X, y, 20)
    r = probe.run()
    finals = [probe.refit(k) for k in range(5)]
    wrong = [margin(q, X[i], y[i]) <= 0 for q, i in zip(finals, probe.rows, strict=True)]
    assert r.estimate == pytest.approx(float(torch.cat(wrong).double().mean()))
    assert probe.score is score and r.pair_correlation > 0.9 and r.adjoint_error < 1e-9


def test_derivative_of_zero_one_is_the_triangular_kernel():
    """Inside and outside the kernel, forward and reverse.  Checking the margin does not see it."""
    m = torch.tensor([-3.0, -0.5, -0.1, 0.0, 0.2, 0.9, 1.1], dtype=F64)
    kernel = torch.tensor([0.0, 0.5, 0.9, 1.0, 0.8, 0.1, 0.0], dtype=F64)  # 1 - |m|, or 0
    for width in (1.0, 2.5):
        score = zero_one(lambda p, x, y: p * x, width)
        one, x = torch.ones((), dtype=F64), m * width
        value, slope = jvp(lambda p: score(p, x, x), (one,), (one,))
        same(value, (m <= 0).to(F64))
        same(slope, -kernel / width * x)  # the margin changes by x
        weights = torch.arange(1.0, 8.0, dtype=F64)
        same(grad(lambda p: weights @ score(p, x, x))(one), weights @ slope)


def test_result():
    X, y, p = problem(200, 40, 8)
    r = CVProbe(p, loss, brier, sgd(0.5), X, y, 20).run()
    low, high = r.interval()
    assert high - low == pytest.approx(2 * 1.959964 * r.se, rel=1e-6)
    assert 0 <= r.C <= r.C_max and r.se_within <= r.se <= r.se_upper
    assert r.interval(0.9)[0] > low and 0 < r.interval(log=True)[0]
    assert (r.n_base_fits, r.n_extra_fits, r.method) == (5, 3, "trajectory")
    signed = CVProbe(p, loss, lambda q, x, y: net(q, x), sgd(0.5), X, y, 20).run(check=0)
    with pytest.raises(ValueError):
        signed.interval(log=True)


def test_loss_bounds_must_hold_for_each_score():
    result = toy().run(check=0)
    with pytest.raises(ValueError, match="outside loss_bounds"):
        result.interval(loss_bounds=(0, 1))
    result.interval(loss_bounds=(-1, 1))


def test_levels_close_to_one():
    r = toy().run(check=0)
    low, high = r.interval(math.nextafter(1.0, 0.0))
    assert 8 < high / r.se < 9 and low == -high
    assert r.interval(1e-300) == (0, 0)


def test_covariance_cap_is_the_largest_ratio():
    for K, b in ((2, 10), (3, 10), (5, 40), (10, 30)):
        L = (K - 1) * b
        ratios = [
            r * math.comb((K - 2) * b, r - 1) / math.comb(L - 1, r - 1) for r in range(1, L + 1)
        ]
        assert covariance_cap(K, b) == pytest.approx(max(ratios))
    assert covariance_cap(5, 10**6) == pytest.approx(27 / 16, rel=1e-5)


def test_warning_and_fallback_when_the_recursion_grows():
    X, y, _ = problem(100, 30)
    g = torch.Generator().manual_seed(2)
    sizes = [30, 8, 8, 8, 8]
    p = {
        f"W{i}": torch.randn(a, b, generator=g, dtype=F64) / b**0.5
        for i, (b, a) in enumerate(zip(sizes, sizes[1:], strict=False))
    }
    p["v"] = torch.randn(8, generator=g, dtype=F64) / 3

    def deep(q, x):
        for i in range(4):
            x = torch.tanh(x @ q[f"W{i}"].T)
        return x @ q["v"]

    def train(q, x, y):
        return bce(deep(q, x), y, reduction="none")

    def score(q, x, y):
        return (torch.sigmoid(deep(q, x)) - y) ** 2

    calm = CVProbe(p, train, score, sgd(0.3), X, y, 40).run(check=0)
    assert calm.growth < 3 and not any("grows" in w for w in calm.warnings)
    wild = CVProbe(p, train, score, sgd(6.0), X, y, 40).run(check=0, fallback=1)
    assert wild.warnings and wild.method == "refit" and wild.n_extra_fits == 20


def test_warning_when_few_rows_carry_the_loss():
    X, y, p = problem(200, 20, 8, signal=0.0)
    y = (X[:, 0] > 0).to(F64)
    X[:, 0] = 8 * X[:, 0] + 4 * torch.sign(X[:, 0])
    y[0] = 1 - y[0]
    r = CVProbe(p, loss, brier, sgd(1.0), X, y, 60).run(check=0)
    assert r.effective_errors < 5 and any("few rows" in w for w in r.warnings)


# ---------------------------------------------------------------- answers known without this module
def test_all_draws_of_sources_and_signs_in_a_problem_solved_by_hand(monkeypatch):
    """Two folds of four rows x = 1, -1, 1, -1, two steps of gradient descent on (p - x)**2 / 2.

    By hand: deleting row j changes the centred score of row i by 5/12 x_i x_j, so C = 25/36.  With
    two rows out of the curvature the recursion gives 1/2 x_i x_j, so its average is 1, not 25/36.
    """
    X = torch.tensor([1.0, -1.0, 1.0, -1.0] * 2, dtype=F64)[:, None]
    probe = CVProbe(
        torch.zeros((), dtype=F64), lambda p, x, y: (p - x[:, 0]) ** 2 / 2,
        lambda p, x, y: 2 + (1 + p) * x[:, 0], sgd(1.0), X, X[:, 0], 2, K=2,
    )  # fmt: skip
    subsets = list(itertools.combinations(range(4), 2))
    raw = []
    signs_of_two = list(itertools.product((1.0, -1.0), repeat=2))
    for a, b, signs in itertools.product(subsets, subsets, signs_of_two):
        with monkeypatch.context() as patch:
            rows = {0: torch.tensor(a), 1: 4 + torch.tensor(b)}
            patch.setattr(probe, "_draw_sources", lambda fold, h, rows=rows: rows[fold])
            patch.setattr(probe, "_draw_signs", lambda h, s=signs: torch.tensor(s, dtype=F64))
            raw.append(sum(probe.cross_term(2, 1)))
    assert len(raw) == 144
    assert math.fsum(raw) / len(raw) == pytest.approx(1.0, abs=1e-12)
    assert probe.refit_cross_term(4) == pytest.approx(25 / 36, abs=1e-12)
    assert float(probe.losses.var(1).mean()) == pytest.approx(4 / 3)
    with pytest.raises(ValueError):
        probe.refit_cross_term(5)


def test_too_many_sources_are_no_improvement(monkeypatch):
    """Two steps on (p - x)^2 / 2 with x = -1, 1.  By hand: deleting x_j moves p by 3/4 x_j, so C is
    4.5.  With h = b no row is left in the curvature, p moves by x_j, and the mean estimate is 8.
    """
    x = torch.tensor([-1.0, 1.0, -1.0, 1.0], dtype=F64)
    probe = CVProbe(x.new_zeros(()), lambda p, x, y: (p - x) ** 2 / 2, line, sgd(1.0), x, x, 2, 2)
    assert probe.refit_cross_term(2) == pytest.approx(4.5)
    for r in (probe.run(h=2), compare(probe.record(0, h=2))):
        assert any("more than half a fold" in w for w in r.warnings)
    assert not any("half a fold" in w for w in probe.run(h=1).warnings)
    found = []
    for signs in itertools.product((-1.0, 1.0), repeat=2):
        monkeypatch.setattr(probe, "_draw_signs", lambda h, s=signs: torch.tensor(s, dtype=F64))
        found += probe.cross_term(2, 1)
    assert sum(found) / 4 == pytest.approx(8)


def test_general_bound_is_reached_when_folds_are_treated_differently():
    """Step t of model k multiplies p by the mean of one other fold, so p is their product.

    All K fold errors are then the same number P, the product of all K means.  So the variance is
    E n P^2 = n / b^K, D = E p^2 = 1 / b^(K-1) and C = (K - 1) D exactly.  The bound for
    exchangeable training, 4/3 D for three folds of two rows, does not hold.
    """
    K, b = 3, 2

    def batches(k, t):
        fold = [j for j in range(K) if j != k][t]
        return torch.arange(fold * b, (fold + 1) * b), torch.full((b,), 1 / b, dtype=F64)

    def probe(x, **options):
        return CVProbe(
            torch.ones((), dtype=F64), lambda p, x, y: (1 - x) * p**2 / 2,
            lambda p, x, y: 1 + p * x, sgd(1.0), x, x, K - 1, K, batches=batches, **options,
        )  # fmt: skip

    signs = list(itertools.product((-1.0, 1.0), repeat=K * b))
    square = within = 0.0
    for x in signs:  # all data sets
        p = probe(torch.tensor(x, dtype=F64))
        errors = p.losses.mean(1) - 1  # the risk of every model is 1
        assert float(errors.max() - errors.min()) == 0
        square += K * b * float(errors.mean()) ** 2 / len(signs)
        within += float(p.losses.var(1).mean()) / len(signs)
    assert within == pytest.approx(1 / b ** (K - 1))
    assert square - within == pytest.approx((K - 1) * within)
    r = p.run(check=0)
    assert not r.exchangeable and r.C_max == pytest.approx((K - 1) * r.D)
    declared = probe(p.X, exchangeable=True).run(check=0)
    assert declared.C_max == pytest.approx(covariance_cap(K, b) * r.D)
    assert covariance_cap(K, b) == pytest.approx(4 / 3)


def test_two_symmetric_procedures_can_differ_without_symmetry():
    """Three folds of two rows, two procedures with random starts, each of them exchangeable.

    Their difference has the same error in every fold, so C = 2 D.  The bound for exchangeable
    training, 4/3 D, does not apply to a pair because each of its members is exchangeable.
    """
    g, N = torch.Generator().manual_seed(0), 20000
    v = torch.zeros(4, 4, dtype=F64)
    v[:2, 2:] = 0.5
    w = torch.randn(N, 3, 4, 4, dtype=F64, generator=g)  # start of the first, for every fold
    z = w - 2 * (w * v).sum((1, 2, 3), keepdim=True) / 3 * v  # of the second: a reflection of it
    x = torch.randn(N, 3, 2, dtype=F64, generator=g)
    seen = torch.stack([x[:, [j for j in range(3) if j != k]].flatten(1) for k in range(3)], 1)
    J = x * torch.einsum("nki,nkij,nkj->nk", seen, w - z, seen)[..., None]
    errors = J.mean(2)
    assert float((errors - errors[:, :1]).abs().max()) < 1e-10
    D, variance = float(J.var(2).mean()), 6 * float((errors.mean(1) ** 2).mean())
    assert (variance - D) / D == pytest.approx(2, rel=0.1) and covariance_cap(3, 2) < 1.4


def test_negative_covariance():
    """Score 2 + x' A p with A' = -A and p the training mean: all fold errors cancel, C = -D."""
    g = torch.Generator().manual_seed(4)
    X = torch.randn(100, 4, generator=g, dtype=F64)
    A = torch.randn(4, 4, generator=g, dtype=F64)
    A = A - A.T
    probe = CVProbe(
        torch.zeros(4, dtype=F64), lambda p, x, y: ((p - x) ** 2).sum(1) / 2,
        lambda p, x, y: 2 + x @ A @ p, sgd(1.0), X, X[:, 0], 1, seed=1,
    )  # fmt: skip
    r = probe.run(rounds=20, check=0)
    assert r.estimate == pytest.approx(2, abs=1e-12)  # no error at all
    assert -1.4 < probe.refit_cross_term(20) / r.D < -0.6
    assert r.C_raw < 0 and r.C == 0 and r.se == r.se_within  # clipping widens the interval
    assert not r.signed and not any("signed" in w for w in r.warnings)
    probe._prepare(1)
    q = probe.run(rounds=20, check=0, signed=True)
    assert q.signed and q.C == max(q.C_raw, -q.D) and q.C_raw == r.C_raw
    assert q.se == math.sqrt((q.D + q.C) / q.n) < 0.7 * r.se
    assert any("close to zero" in w for w in q.warnings)
    c = compare(probe.record(1, rounds=20, check=0), signed=True)
    assert c.signed and c.C == max(c.C_raw, -c.D) < 0
    plain = small_probe()  # a positive estimate is the same either way
    a, b = plain.record(0, check=0), plain.record(0, check=0)
    assert compare(a).C == compare(b, signed=True).C > 0


# ----------------------------------------------------------------------------------- against refits
def example_table(n, K, d, width):
    """Two-layer network, and for all k, j the centred effects by :meth:`forward` and by refits."""
    X, y, p = problem(n, d, width)

    def effects_of(optimizer, batches, steps):
        probe = CVProbe(p, loss, brier, optimizer, X, y, steps, K, batches=batches)
        rows = torch.arange(n)
        one_by_one = lambda k, j: probe.forward(k, unit(n, j), unit(n, j).bool())[0]  # noqa: E731
        refits = lambda k, j: probe.losses[k] - probe._losses_without(k, j)  # noqa: E731
        return effects(probe, rows, one_by_one), effects(probe, rows, refits), probe

    return X, y, p, effects_of


TRAINING = {  # optimizer, mini-batches?, largest relative error of one reading, of all, of C
    "gradient descent": (sgd(0.7), False, 0.05, 0.12, 0.02),
    "momentum, mini-batches": (sgd(0.1, 0.9), True, 0.05, 0.05, 0.01),
    "adam, true derivative": (adam(0.02, smoothing=0.0), False, 0.6, 0.8, 0.3),
    "adam, smoothed": (adam(0.02), False, 0.6, 0.6, 0.15),
}


def schedule_of(small, n=60, K=5):
    if small:
        return minibatches(n, K, 12, 3)
    full = [torch.arange(n)[torch.arange(n) // (n // K) != k] for k in range(K)]
    weight = torch.full((n - n // K,), 1 / (n - n // K), dtype=F64)
    return (lambda k, t: (full[k], weight)), 12


@pytest.mark.parametrize("name", TRAINING)
def test_error_of_a_reading_is_proportional_to_the_weight_of_the_row(name):
    """Why there is an error at all, and how large it may be.

    A reading is the change of a loss to first order in the weight of the deleted row.  Give that
    row the weight w instead of 1: the relative error must shrink like w.  The tolerance follows
    from this and has no constant to tune: from one decade to the next the error falls by 10,
    within 25% for the next order.  Smoothed Adam differentiates another function on purpose; its
    error levels off instead, below 40% in this problem.
    """
    optimizer, small, bound, _, _ = TRAINING[name]
    X, y, p = problem(60, 20, 4)
    batches, steps = schedule_of(small)
    for fold, j in ((0, 20), (3, 5)):
        error = []
        for w in (1.0, 1e-2, 1e-3):

            def scaled(k, t, w=w, j=j):
                rows, weights = batches(k, t)
                return rows, torch.where(rows == j, w * weights, weights)

            probe = CVProbe(p, loss, brier, optimizer, X, y, steps, batches=scaled)
            linear = probe.forward(fold, unit(60, j), unit(60, j).bool())[0]
            true = probe.losses[fold] - probe._losses_without(fold, j)
            error.append(float((linear - true).norm() / true.norm()))
        assert error[0] < bound
        if name == "adam, smoothed":
            assert error[2] < 0.4
        else:
            assert error[2] < 1e-3 and error[1] / error[2] == pytest.approx(10, rel=0.25)


@pytest.mark.parametrize("name", TRAINING)
def test_all_readings_against_all_refits(name):
    """Every row deleted from every model, 240 refits: no sampling error on either side.

    The tolerances are the errors of one reading established above, and for C the measured error of
    this problem rounded up; they guard against changes, they are not guarantees.
    """
    optimizer, small, _, bound, bound_C = TRAINING[name]
    n = 60
    _, _, _, effects_of = example_table(n, 5, 20, 4)
    a, z, probe = effects_of(optimizer, *schedule_of(small))
    assert float((a - z).norm() / z.norm()) < bound
    read, true = float((a * a.T).sum()) / n, float((z * z.T).sum()) / n
    assert read == pytest.approx(true, rel=bound_C)
    assert probe.refit_cross_term(12) == pytest.approx(true, rel=1e-10)


@pytest.mark.parametrize("steps", [1, 12])
def test_deletion_with_renormalised_weights(steps):
    """Weights 1/(L-1) for the other rows: every effect changes, C by the factor (L/(L-1))^2.

    For the mean of a linear score this is exact, d_other = L/(L-1) d + c_i, and the row effects c_i
    cancel because d is centred over the deleted rows of a fold as well.  In a network it holds to
    first order: what is left is far smaller than the factor itself.
    """
    n, L = 60, 48
    X, y, p, effects_of = example_table(n, 5, 20, 4)
    full, _ = schedule_of(False)
    linear = steps == 1
    if linear:
        x = X[:, 0] - X[:, 0].view(5, 12).mean(1).repeat_interleave(12) + 0.3
        training, score, p = (lambda q, x, y: -q * x), line, x.new_tensor(1.0)
        data, probe = x, CVProbe(p, training, score, sgd(1.0), x, y, 1)
        plain = effects(probe, torch.arange(n), lambda k, j: probe._change(k, j))
    else:
        training, score, data = loss, brier, X
        _, plain, probe = effects_of(sgd(0.7), full, steps)
    rate = 1.0 if linear else 0.7

    def renormalised(k, j):
        rows, params = full(k, 0)[0], p
        w = (rows != j) / torch.tensor(L - 1.0, dtype=F64)
        for _ in range(steps):
            g = grad(lambda q: (w * training(q, data[rows], y[rows])).sum())(params)
            params = tree_map(lambda a, b: a - rate * b, params, g)
        i = probe.rows[k]
        return probe.losses[k] - score(params, data[i], y[i])

    other = effects(probe, torch.arange(n), renormalised)
    assert float((other - plain).norm() / plain.norm()) > 0.05
    C, C_other = (float((e * e.T).sum()) / n for e in (plain, other))
    ratio = C_other / C / (L / (L - 1)) ** 2
    assert ratio == pytest.approx(1, abs=1e-10 if linear else 0.01)


# ------------------------------------------------------------------------- every random number once
@pytest.mark.parametrize("name", ["sgd", "adam"])
def test_random_starts_and_batches_are_drawn_once(name):
    """Functions that return something new on every call: training, readings and refits agree."""
    n, K, T, size = 40, 5, 12, 7
    X, y, _ = problem(n)
    init_calls, batch_calls, rate_calls = [0] * K, collections.Counter(), collections.Counter()
    given = {}
    starts, order = torch.Generator().manual_seed(1), torch.Generator().manual_seed(2)
    train = [torch.arange(n)[torch.arange(n) // 8 != k] for k in range(K)]
    buffer = torch.zeros(size, dtype=torch.long)

    def params(k):
        init_calls[k] += 1
        given[k] = torch.randn(6, generator=starts, dtype=F64)
        return given[k]

    def batches(k, t):
        batch_calls[k, t] += 1
        buffer[:] = train[k][torch.randperm(32, generator=order)[:size]]  # the same tensor again
        given[k, t] = buffer.clone()
        return buffer, torch.full((size,), 1 / size, dtype=F64)

    def rate(t):
        rate_calls[t] += 1
        return 0.1 / (1 + t) / rate_calls[t]

    optimizer = sgd(rate, 0.9, 0.01) if name == "sgd" else adam(rate)
    probe = CVProbe(
        params, lambda p, x, y: (x @ p - y) ** 2 / 2, lambda p, x, y: x @ p, optimizer, X, y, T, K,
        batches=batches, store_every=3,
    )  # fmt: skip
    for k in range(K):  # every fold and step used its own batch and its own learning rate
        q = torch.nn.Parameter(given[k].clone())
        settings = {"momentum": 0.9, "weight_decay": 0.01} if name == "sgd" else {}
        peer = (torch.optim.SGD if name == "sgd" else torch.optim.Adam)([q], lr=1.0, **settings)
        for t in range(T):
            same(probe._state(k, t)[0], q.detach(), rtol=1e-10, atol=1e-12)
            rows, peer.param_groups[0]["lr"] = given[k, t], 0.1 / (1 + t)
            peer.zero_grad()
            ((X[rows] @ q - y[rows]) ** 2 / 2).mean().backward()
            peer.step()
        same(probe._state(k, T)[0], q.detach(), rtol=1e-10, atol=1e-12)
    g = torch.Generator().manual_seed(3)
    for k, j in ((1, 20), (4, 3)):
        torch.testing.assert_close(probe.refit(k), probe._state(k, T)[0], rtol=0, atol=0)
        one, removed = unit(n, j), unit(n, j).bool()
        change, shift = probe.forward(k, one, removed)
        weights = torch.randn(8, generator=g, dtype=F64)
        torch.testing.assert_close(
            weights @ change, one @ probe.reverse(k, weights, removed), rtol=1e-10, atol=1e-12
        )
        if name == "sgd":  # linear gradients: exact
            torch.testing.assert_close(
                shift, probe.refit(k) - probe.refit(k, drop=j), rtol=1e-10, atol=1e-12
            )
    assert init_calls == [1] * K
    assert all(batch_calls[k, t] == 1 for k in range(K) for t in range(T))
    assert all(rate_calls[t] == 1 for t in range(T))


# ----------------------------------------------------------------------------------- refused inputs
def test_refuses_impossible_numbers():
    X, y, p = problem(20)

    def probe(n=20, K=5, steps=3, **options):
        return CVProbe(p, loss, brier, sgd(0.5), X[:n], y[:n], steps, K, **options)

    for options in (
        {"n": 5}, {"n": 0}, {"n": 18}, {"K": 1}, {"steps": 0}, {"chunk": 0}, {"store_every": 0},
        {"steps": 2.5},
    ):  # fmt: skip
        with pytest.raises(ValueError):
            probe(**options)
    good = probe()  # four rows per fold
    for options in (
        {"h": 0}, {"h": 5}, {"rounds": 0}, {"rounds": -1}, {"max_rounds": 0}, {"check": -1},
        {"fallback": 0}, {"fallback": 5}, {"fallback": "refit"}, {"mode": "all"}, {"tol": -1.0},
        {"tol": math.nan}, {"check": True}, {"h": 2.0}, {"rounds": "2"},
    ):  # fmt: skip
        with pytest.raises(ValueError):
            good.run(**options)
    for m in (0, 5):
        with pytest.raises(ValueError):
            good.refit_cross_term(m)
    with pytest.raises(ValueError):
        good.cross_term(2, 0)
    for level in (0.0, 1.0, 95):
        with pytest.raises(ValueError):
            good.run(check=0).interval(level)
    for bandwidth in (0.0, -1.0, math.nan, math.inf):
        with pytest.raises(ValueError):
            zero_one(net, bandwidth)
    for wrong in (math.nan, math.inf, -0.1):
        for make in (
            lambda: sgd(wrong), lambda: adam(wrong), lambda: sgd(lambda t: wrong),
            lambda: sgd(0.1, wrong), lambda: sgd(0.1, 0.5, wrong), lambda: adam(0.1, b1=wrong),
            lambda: adam(0.1, b2=wrong), lambda: adam(0.1, eps=wrong),
            lambda: adam(0.1, smoothing=wrong),
        ):  # fmt: skip
            with pytest.raises(ValueError):
                make()
    for make in (lambda: sgd(1.0, 1.0), lambda: adam(1.0, 1.0), lambda: adam(1.0, 0.9, 1.0),
                 lambda: adam(1.0, eps=0.0)):  # fmt: skip
        with pytest.raises(ValueError):
            make()
    with pytest.raises(ValueError, match="None, True or False"):
        probe(exchangeable=1)


def test_forward_reverse_and_refit_check_their_arguments():
    probe = small_probe()
    one, own, weights = unit(60, 20), unit(60, 3), torch.ones(12, dtype=F64)
    with pytest.raises(ValueError, match="marked as removed"):  # it would stay in the curvature
        probe.forward(0, one, unit(60, 25).bool())
    for removed in (own.bool(), one, one.bool()[:59], one.bool()[None]):
        for call in (lambda m: probe.forward(0, one, m), lambda m: probe.reverse(0, weights, m)):
            with pytest.raises(ValueError):
                call(removed)
    for call in (
        lambda: probe.forward(0, one[:59], one.bool()), lambda: probe.forward(-1, one, one.bool()),
        lambda: probe.reverse(0, weights[:1], one.bool()), lambda: probe.refit(5),
        lambda: probe.reverse(5, weights, one.bool()), lambda: probe.refit(0, 60),
        lambda: probe.refit(0, -1), lambda: probe.refit(0.0),
    ):  # fmt: skip
        with pytest.raises(ValueError):
            call()
    with pytest.raises(ValueError, match="not a training row"):
        probe.refit(0, drop=3)


def test_rejects_unequal_folds():
    X, y, p = problem()
    with pytest.raises(ValueError, match="equal folds"):
        CVProbe(p, loss, brier, sgd(0.5), X[:58], y[:58], 5)


def test_refuses_batches_that_are_not_training_rows():
    X, y, p = problem(20)
    w = torch.full((3,), 1 / 3, dtype=F64)
    for rows, weights in (
        (lambda k: torch.tensor([4 * k, 0, 1]), w),  # a held-out row
        (lambda k: torch.tensor([0, 1, 20]), w),
        (lambda k: torch.tensor([0, 1, -1]), w),
        (lambda k: torch.tensor([0.0, 1.0, 2.0]), w),
        (lambda k: torch.tensor([True, False, True]), w),
        (lambda k: 4 * ((k + 1) % 5) + torch.arange(3), w[:2]),
        (lambda k: 4 * ((k + 1) % 5) + torch.arange(3), w * math.nan),
    ):
        with pytest.raises(ValueError):
            CVProbe(p, loss, brier, sgd(0.5), X, y, 3, batches=lambda k, t: (rows(k), weights))


# ---------------------------------------------------------------------------- failures and warnings
@pytest.mark.parametrize("slope, alarm", [(0.6, True), (0.8, False), (1.9, False), (2.1, True)])
def test_range_of_slopes_that_pass(slope, alarm):
    """Readings that are all 0.7 times the truth give half of C, so smaller slopes must not pass."""
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    probe.check_against_refits = lambda *a: (1.0, slope)
    assert any("misses" in w for w in probe.run().warnings) == alarm


@pytest.mark.parametrize("value", [math.nan, math.inf])
def test_an_estimate_that_is_not_finite_is_never_used(value, monkeypatch):
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    broken = torch.full((12,), value, dtype=F64)
    monkeypatch.setattr(probe, "forward", lambda *a, **b: (broken, None))
    r = probe.run()
    assert (r.method, r.C, r.se) == ("bound", r.C_max, r.se_upper) and r.warnings
    assert not math.isfinite(r.C_raw)
    assert probe.run(fallback=2).method == "refit"
    monkeypatch.setattr(probe, "refit_cross_term", lambda m: math.nan)
    assert probe.run(fallback=2).method == "bound"


def test_diverged_training_raises():
    X, y, p = problem()
    probe = CVProbe(
        torch.ones(6, dtype=F64), lambda p, x, y: (x @ p - y) ** 2 / 2,
        lambda p, x, y: (x @ p - y) ** 2, sgd(1e9), X, y, 60,
    )  # fmt: skip
    with pytest.raises(FloatingPointError, match="diverged"):
        probe.run()


def test_fallback_to_the_upper_bound():
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    probe.check_against_refits = lambda *a: (0.1, 1.0)
    assert probe.run().method == "trajectory" and probe.run().warnings
    r = probe.run(fallback="bound")
    assert (r.method, r.se, r.n_extra_fits) == ("bound", r.se_upper, 3)


def test_exchangeable_is_assumed_only_where_it_is_known():
    X, y, p = problem()
    batches, steps = minibatches(60, 5, 12, 1)

    def make(params=p, train=loss, **options):
        return CVProbe(params, train, brier, sgd(0.5), X, y, steps, **options)

    def noisy(q, x, y, fold, t, rows):
        return loss(q, x, y)

    assert make().exchangeable and make(batches=batches, exchangeable=True).exchangeable
    for unknown in (make(batches=batches), make(params=lambda k: p), make(exchangeable=False),
                    make(train=noisy, stochastic=True)):  # fmt: skip
        assert not unknown.exchangeable
    known, declared, unknown = make(), make(batches=batches, exchangeable=True), unknown
    record = {probe: probe.record(0, rounds=1, check=0) for probe in (known, declared, unknown)}
    cap = covariance_cap(5, 12)
    for a, b, sharp in ((known, known, True), (known, declared, False), (declared, known, False),
                        (declared, declared, False), (known, unknown, False)):  # fmt: skip
        for given, expected in ((None, sharp), (True, True), (False, False)):
            pair = PairedProbe(a, b, exchangeable=given).run(rounds=1, check=0)
            apart = compare(record[a], record[b], exchangeable=given)
            for r in (pair, apart):
                assert r.exchangeable == expected
                assert r.C_max == pytest.approx((cap if expected else 4) * r.D)
    assert compare(record[declared]).exchangeable and not compare(record[unknown]).exchangeable


def test_deletions_without_any_effect_are_not_a_failure():
    """A frozen model: nothing changes, linearised or refitted.  The check cannot say anything."""
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.0), X, y, 5)
    assert all(math.isnan(v) for v in probe.check_against_refits())
    r = probe.run()
    assert (r.C, r.method) == (0, "trajectory")
    assert any("says nothing" in w for w in compare(probe.record(0)).warnings)
    assert any("says nothing" in w for w in r.warnings)
    assert not any("misses" in w for w in r.warnings)
    assert probe.run(fallback=2).method == "trajectory"
    changed = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    changed.forward = lambda *a, **b: (torch.zeros(12, dtype=F64), None)
    assert changed.check_against_refits() == (0, 0)


def test_a_score_without_a_derivative_is_mentioned():
    r = small_probe(score=lambda q, x, y: (margin(q, x, y) <= 0).to(F64)).run()
    assert r.C == 0 and any("see zero_one" in w for w in r.warnings)


@pytest.mark.parametrize("mode", ["pairs", "ring", "pooled"])
def test_the_self_check_looks_everywhere(mode):
    """After two rounds every model was read for deletions from the other folds, and every forward
    pass was watched for growth.  A row is checked with the curvature it was read with."""
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    probe.cross_term(3, 2, mode)
    seen = {(fold, j // 12) for _, fold, j, _ in probe._influential}
    if mode == "pairs":
        assert seen == {(k, l) for k in range(5) for l in range(5) if k != l}  # noqa: E741
    assert {k for k, _ in seen} == set(range(5)) == {l for _, l in seen}  # noqa: E741
    assert len(probe._growth) == {"pairs": 20, "ring": 10, "pooled": 10}[mode]
    assert len(probe._influential) <= 64
    for _, fold, j, removed in probe._influential:  # row numbers, not masks of length n
        assert len(removed) == (12 if mode == "pooled" else 3)
        assert j in removed and not (removed // 12 == fold).any()
    correlation, slope = probe.check_against_refits(4, 3, mode)
    assert correlation > 0.9 and 0.7 < slope < 1.4


def test_growth_that_is_not_a_number_raises_the_alarm(monkeypatch):
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)

    def cross_term(h, rounds, mode):
        probe._growth += [0.5, math.nan, 0.7]
        return [0.0] * 10 * rounds

    monkeypatch.setattr(probe, "cross_term", cross_term)
    r = probe.run(rounds=2, check=0)
    assert r.growth == math.inf and any("grows" in w for w in r.warnings)


def test_two_passed_checks_say_nothing_about_a_difference():
    """The linearised effects of both are equal, the true ones are not."""
    a = toy(lambda p, x, y: (p + 0.25 + (p - 1) ** 3) * x)
    b = toy()
    pair = PairedProbe(a, b)
    assert pair.refit_cross_term(2) > 0
    apart, joint = compare(a.record(0), b.record(0)), pair.run(rounds=2, mode="pooled")
    for r in (apart, joint):
        assert r.C_raw == pytest.approx(0, abs=1e-12)
        assert (r.pair_correlation, r.pair_slope) == (0, 0)
        assert any("misses" in w for w in r.warnings)
        assert PairedProbe(a, b).run(rounds=2, fallback="bound").method == "bound"
    assert apart.separate_checks == (pytest.approx((1, 0.8)), pytest.approx((1, 1)))
    assert not any("misses" in w for r in (a, b) for w in compare(r.record(0)).warnings)
    half = compare(a.record(0), b.record(0, check=0))
    assert math.isnan(half.pair_slope) and any("not checked" in w for w in half.warnings)


def test_records_check_the_same_rows():
    a, b = two_procedures()
    first, second = a.record(4, h=3, check=3), b.record(4, h=3, check=1)
    r = compare(first, second)
    assert r.pair_correlation > 0.9 and r.n_extra_fits == 6 + 2
    assert first["check_true"].shape == (3, 12) and second["check_true"].shape == (1, 12)
    pair = PairedProbe(a, b).record(4, h=3, check=3)
    same(first["check_true"][:1] - second["check_true"], pair["check_true"][:1])
    same(first["check_linear"][:1] - second["check_linear"], pair["check_linear"][:1])


# ---------------------------------------------------------------------------- pairs and their noise
def test_ring_gives_every_pair_the_same_chance(monkeypatch):
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 2)
    part = torch.randn(5, 5, generator=torch.Generator().manual_seed(0), dtype=F64)
    part = part + part.T
    monkeypatch.setattr(probe, "_pair_block", lambda k, l, h: float(part[k, l]))  # noqa: E741
    everything = sum(probe.cross_term(3, 1))
    assert everything == pytest.approx(float(part.triu(1).sum()))
    rings = []
    for cycle in itertools.permutations(range(5)):
        monkeypatch.setattr(probe, "_draw_cycle", lambda cycle=cycle: list(cycle))
        rings.append(sum(probe.cross_term(3, 1, "ring")))
    assert sum(rings) / 120 == pytest.approx(everything)
    monkeypatch.undo()
    cycles = {tuple(probe._draw_cycle()) for _ in range(50)}
    assert len(cycles) > 20


def test_monte_carlo_error_ignores_differences_between_pairs(monkeypatch):
    X, y, p = problem(12, 3, 2)
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 3, K=3)
    monkeypatch.setattr(probe, "cross_term", lambda h, rounds, mode: [1.0, 0.0, 0.0] * rounds)
    assert probe.run(rounds=2, check=0).C_se == 0


@pytest.mark.parametrize("mode", ["pairs", "pooled"])
def test_the_square_of_the_monte_carlo_error_is_unbiased(mode, monkeypatch):
    """Blocks with known means and known, for ``pooled`` also shared, noise; two fixed rounds."""
    X, y, p = problem(12, 3, 2)
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 3, K=3)
    g = torch.Generator().manual_seed(0)
    means, sd = torch.tensor([3.0, 0.0, -1.0]), torch.tensor([0.1, 0.2, 0.3])
    shared, variance = (0.4, 9 * 0.16 + 0.14) if mode == "pooled" else (0.0, 0.14)

    def blocks(h, rounds, mode):
        common = shared * torch.randn(rounds, 1, generator=g)
        return (means + common + sd * torch.randn(rounds, 3, generator=g)).flatten().tolist()

    monkeypatch.setattr(probe, "cross_term", blocks)
    runs = [probe.run(rounds=2, check=0, mode=mode).C_se ** 2 for _ in range(1000)]
    assert sum(runs) / 1000 == pytest.approx(variance / 2, rel=0.15)


def test_monte_carlo_error_over_all_draws(monkeypatch):
    """x = 0, 1, 0, 1: a round gives 1/2 if it draws both ones, else 0.  Mean 1/8, variance 3/64."""
    probe = toy(x=(0.0, 1.0, 0.0, 1.0), start=0.0)
    draws = []
    monkeypatch.setattr(probe, "_draw_sources", lambda fold, h: probe.rows[fold][draws.pop()][None])
    found = []
    for drawn in itertools.product((0, 1), repeat=4):
        draws[:] = drawn
        r = probe.run(rounds=2, check=0)
        found.append((r.C_raw, r.C_se**2, r.C_se))
    C, square, error = (math.fsum(column) / 16 for column in zip(*found, strict=True))
    assert (C, square) == (pytest.approx(1 / 8), pytest.approx(3 / 64 / 2))
    assert error == pytest.approx(3 / 32) and error < math.sqrt(3 / 128)  # itself it is too small
    zeros = itertools.repeat(0)
    monkeypatch.setattr(probe, "_draw_sources", lambda fold, h: probe.rows[fold][next(zeros)][None])
    r = probe.run(check=0)  # rounds that agree on zero are no reason to stop
    assert (r.rounds, r.C_raw, r.C_se) == (8, 0, 0)
    assert any("0 of 8 products" in w for w in r.warnings)
    monkeypatch.undo()
    assert probe.refit_cross_term(2) == pytest.approx(1 / 8)


def test_one_round_has_no_monte_carlo_error():
    X, y, p = problem()
    probe = CVProbe(p, loss, brier, sgd(0.5), X, y, 5)
    r = probe.run(rounds=1, check=0)
    assert math.isnan(r.C_se) and any("one round" in w for w in r.warnings)
    assert probe.run(max_rounds=1, check=0).rounds == 1
    assert probe.run(check=0, tol=1e9).rounds == 2 and probe.run(check=0, tol=0.0).rounds == 8


# ----------------------------------------------------------------------------------- the error rate
def test_zero_one_does_not_depend_on_chunk():
    """The bandwidth belongs to the fold.  Chunks of 7 leave a last piece of one of the 15 rows."""
    X, y, p = problem(75, 20, 6)

    whole, pieces = (
        CVProbe(p, loss, zero_one(margin), sgd(0.5), X, y, 8, chunk=chunk) for chunk in (None, 7)
    )
    assert torch.equal(whole.losses, pieces.losses)
    a, b = whole.run(), pieces.run()
    assert (a.D, a.warnings) == (b.D, b.warnings)
    assert a.C_raw == pytest.approx(b.C_raw, rel=1e-9) and a.C_raw != 0
    m = margin(whole.refit(2), X[30:45], y[30:45])
    assert whole._width(2) == pytest.approx(float(m.std()) * 15**-0.2)
    with pytest.raises(ValueError):
        zero_one(margin)(p, X[:1], y[:1])


def test_warning_when_no_margin_lies_near_zero():
    """The derivative of the error rate is then zero everywhere, and so is C."""
    X, y, p = problem(100, 20, 6)
    score = zero_one(margin, bandwidth=1e-5)
    r = CVProbe(p, loss, score, sgd(0.5), X, y, 8).run()
    assert r.C == 0 and any("rests on 0 rows" in w for w in r.warnings)


# --------------------------------------------------------------------------------------- the result
def result(**changes):
    X, y, p = problem()
    r = CVProbe(p, loss, brier, sgd(0.5), X, y, 5).run(check=0)
    return dataclasses.replace(r, **changes)


def test_p_value_without_a_standard_error():
    assert 0 < result(estimate=0.1).p_value(0.0) < 1
    for D in (math.nan, 0.0):
        r = result(D=D, C=0.0, estimate=0.1)
        assert math.isnan(r.p_value(0.0)) and r.p_value(0.1) == 1


def test_losses_that_are_all_equal():
    """No error in any fold is no information about the variance."""
    X, y, p = problem()
    r = CVProbe(p, loss, lambda q, x, y: 0 * net(q, x), sgd(0.5), X, y, 5).run(check=0)
    assert (r.D, r.se, r.effective_errors) == (0, 0, 0)
    assert any("means nothing" in w for w in r.warnings) and math.isnan(r.p_value(0.1))


def test_uneven_losses_are_reported_once():
    """By the skewness, and by the kurtosis where it says more: two opposite rows are not skewed."""
    probe = small_probe()
    rare, opposite = torch.zeros(2, 5, 12, dtype=F64)
    rare[0, :2], opposite[0, 0], opposite[1, 0] = 1, 3, -3
    for losses, log in ((rare, True), (opposite, False)):
        for shift in (0.0, -7.0):
            probe.losses = losses + shift
            r = probe.run(check=0)
            kind = "skewed" if log else "heavy-tailed"
            assert (r.effective_errors < 5) == log and r.effective_tails < 5
            assert [w for w in r.warnings if "effective errors" in w] == [
                w for w in r.warnings if w.startswith(f"{kind} losses, a few rows")
            ]
    skewed = torch.zeros(5, 12, dtype=F64)
    skewed[:, 0] = 1  # five errors of 60
    for shift, hint in ((0.0, "log=True"), (-7.0, "may be short")):
        probe.losses = skewed + shift
        found = [w for w in probe.run(check=0).warnings if "effective errors" in w]
        assert len(found) == 1 and hint in found[0]


# --------------------------------------------------------------------------- records of single runs
def two_procedures(**kwargs):
    """Networks of different width, trained with different steps for different times."""
    X, y, small = problem()
    wide = problem(width=9, seed=3)[2]
    a = CVProbe(small, loss, brier, sgd(0.7), X, y, 6, **kwargs)
    return a, CVProbe(wide, loss, brier, sgd(0.3, 0.9), X, y, 9, **kwargs)


@pytest.mark.parametrize("rounds", [1, 3])
def test_records_give_the_same_result_as_a_joint_run(rounds):
    """Made apart, compared later: same sources, same signs, same interval up to rounding."""
    a, b = two_procedures(seed=7)
    pair = PairedProbe(a, b, 7)
    for mode, numbers in (("pooled", 5 * 4), ("pairs", 5 * 4 * 4)):
        options = {"h": 4, "rounds": rounds, "check": 0, "mode": mode}
        first, second, both = (p.record(7, **options) for p in (a, b, pair))
        assert first["alpha"].shape == first["beta"].shape == (rounds, numbers)
        for joint, single, apart in (
            (pair, both, compare(first, second)), (a, first, compare(first)),
        ):  # fmt: skip
            joint._prepare(7)
            r = joint.run(**options) if mode == "pooled" else compare(single)
            assert r.C_raw != 0 and apart.method == "records"
            for field in dataclasses.fields(r):
                if field.name not in ("method", "warnings", "separate_checks"):
                    x, z = getattr(apart, field.name), getattr(r, field.name)
                    same_value = x is z is None or x == pytest.approx(
                        z, rel=1e-10, abs=1e-13, nan_ok=True)
                    assert same_value, field.name
            assert apart.interval() == pytest.approx(r.interval(), rel=1e-10)
            assert apart.warnings == r.warnings


def test_records_that_do_not_belong_together_are_refused():
    a, b = two_procedures()
    first = a.record(1, h=3, check=0)
    for name, other in (
        ("seed", b.record(2, h=3, check=0)),
        ("h", b.record(1, h=4, check=0)),
        ("rounds", b.record(1, h=3, rounds=1, check=0)),
        ("mode", b.record(1, h=3, check=0, mode="pooled")),
        ("rows", b.record(1, h=3, check=0, rows=torch.arange(60))),
    ):
        with pytest.raises(ValueError, match=f"different.* {name}"):
            compare(first, other)
    X, y, p = problem()
    six = CVProbe(p, loss, brier, sgd(0.7), X, y, 3, 6)
    with pytest.raises(ValueError, match="different K"):
        compare(first, six.record(1, h=3, check=0))
    with pytest.raises(ValueError, match="mode"):
        a.record(1, mode="ring")


def test_damaged_records_are_refused():
    a, _ = two_procedures()
    good = a.record(1, h=3, check=1)
    for key in ("loss", "alpha", "beta", "check_linear", "check_true"):
        for damage in (lambda v: v[..., :1], lambda v: v[None], lambda v: v[:0]):
            bad = {**good, key: damage(good[key])}
            for pair in ((bad,), (bad, good), (good, bad)):
                with pytest.raises(ValueError, match="damaged record"):
                    compare(*pair)
    old_format = {**good, "meta": {**good["meta"], "format": 1}}
    for bad in (old_format, {**good, "meta": {}}, {k: v for k, v in good.items() if k != "meta"}):
        with pytest.raises(ValueError, match="format"):
            compare(bad)
    other = {**good, "meta": {**good["meta"], "design": "0"}}  # other sources, the same seed
    with pytest.raises(ValueError, match="different design"):
        compare(good, other)


def test_a_record_leaves_the_probe_alone():
    (a, _), (b, _) = two_procedures(), two_procedures()

    def state(probe):
        entries = [(s, k, j, rows.tolist()) for s, k, j, rows in probe._influential]
        return (entries, list(probe._growth), list(probe._support),
                probe._generator.get_state().tolist(), probe.losses.tolist())  # fmt: skip

    a.cross_term(3, 1), b.cross_term(3, 1)
    before = state(a)
    record = a.record(5, h=3)
    assert state(a) == before == state(b)
    for value in (record[key] for key in ("loss", "alpha", "beta", "check_linear", "check_true")):
        value.zero_()  # a record is a copy
    assert state(a) == before
    assert a.run(check=1) == b.run(check=1)
    again, once_more = a.record(5, h=3), b.record(5, h=3)
    assert all(torch.equal(again[key], once_more[key]) for key in ("loss", "alpha", "beta"))
    assert again["learner"] == once_more["learner"] and again["meta"] == once_more["meta"]


def test_an_error_leaves_the_probe_alone(monkeypatch):
    probe = small_probe()
    probe.cross_term(3, 1)
    before = probe._influential, probe._growth, probe._support, probe._generator
    monkeypatch.setattr(probe, "_largest", lambda number: 1 / 0)
    with pytest.raises(ZeroDivisionError):
        probe.record(0)
    after = probe._influential, probe._growth, probe._support, probe._generator
    assert all(x is z for x, z in zip(before, after, strict=True))


def test_records_survive_storage():
    numpy = pytest.importorskip("numpy")
    a, b = two_procedures()
    records = a.record(3, h=3), b.record(3, h=3)
    expected = compare(*records)
    assert expected.n_extra_fits == 8 and expected.pair_correlation > 0.9
    loaded = []
    for record in records:
        one, two = io.BytesIO(), io.BytesIO()
        torch.save(record, one)
        numpy.savez(two, **record)
        one.seek(0), two.seek(0)
        loaded.append((torch.load(one, weights_only=True), numpy.load(two, allow_pickle=True)))
    for first, second in zip(*loaded, strict=True):
        assert compare(first, second) == expected


def test_a_failed_check_of_either_record_is_reported():
    a, b = two_procedures()
    good, bad = a.record(3, h=3), b.record(3, h=3)
    r = compare(good, bad)
    assert not any("misses" in w or "grows" in w or "disagree" in w for w in r.warnings)
    bad["learner"]["agreement"] = 0.3, 0.9
    for pair, name in (((good, bad), "second"), ((bad, good), "first")):
        q = compare(*pair)
        assert any(w.startswith(f"{name} record by itself: the linear") for w in q.warnings)
        assert q.pair_correlation == r.pair_correlation  # that of the difference
        assert (0.3, 0.9) in q.separate_checks
    alone = compare(bad)
    assert alone.pair_correlation == 0.3 and any("misses" in w for w in alone.warnings)
    bad["learner"]["growth"] = 5.0
    assert any("grows" in w for w in compare(good, bad).warnings)
    bad["alpha"][0, 0] = math.nan
    with pytest.raises(ValueError, match="alpha"):
        compare(good, bad)


# ------------------------------------------------------------------------------------- example
def test_example(capsys):
    """The printed numbers are finite, in order, and those of the objects behind them."""
    scope = runpy.run_path(str(EXAMPLE))
    printed = capsys.readouterr().out
    line_of_result = r"^(.+) ([\d.]+), nominal 95% interval \[([\d.]+), ([\d.]+)\]$"
    found = re.findall(line_of_result, printed, re.M)
    assert [name for name, *_ in found] == ["Brier score", "error rate"]
    for _, *numbers in found:
        estimate, low, high = map(float, numbers)
        assert 0 < low < estimate < high < 1 and high - low < 0.3
    assert found[-1][1:] == tuple(f"{v:.3f}" for v in (scope["r"].estimate, *scope["r"].interval()))
    assert "nan" not in printed and "misses" not in printed
