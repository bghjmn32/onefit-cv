"""``StreamingProbe``: the number of the two passes of ``CVProbe``, read inside a training loop."""

import gc
import math

import numpy as np
import pytest

torch = pytest.importorskip("torch")

import cvtrace.torch as cvt  # noqa: E402
from cvtrace import mu_bound  # noqa: E402
from cvtrace.cvprobe import CVProbe, Optimizer, adam, sgd, tree_map  # noqa: E402
from cvtrace.torch.streaming import _Run  # noqa: E402

nn, F = torch.nn, torch.nn.functional
n, d, K, steps, size = 40, 5, 4, 12, 8
b = n // K


@pytest.fixture(autouse=True)
def one_thread():
    before = torch.get_num_threads()
    torch.set_num_threads(1)
    yield
    torch.set_num_threads(before)


@pytest.fixture(scope="module")
def data():
    g = torch.Generator().manual_seed(0)
    X = torch.randn(n, d, generator=g, dtype=torch.float64)
    return X, (torch.rand(n, generator=g) < torch.sigmoid(2 * X[:, 0])).long()


def network(dtype=torch.float64):
    torch.manual_seed(7)
    return nn.Sequential(nn.Linear(d, 6), nn.Tanh(), nn.LayerNorm(6), nn.Linear(6, 2)).to(dtype)


def loss(model, x, y):
    return F.cross_entropy(model(x), y, reduction="none")


def brier(model, x, y):
    return (model(x).softmax(-1)[:, 1] - y) ** 2


def table(train, fold, count=steps):
    """Row numbers of every batch."""
    g = torch.Generator().manual_seed(100 + fold)
    return [train[torch.randperm(len(train), generator=g)[:size]] for _ in range(count)]


def run(probe, X, y, make, net=network, before_step=None, order=range(K), count=steps, call=loss):
    models = {}
    for k in order:
        model = net()
        optimizer = make(model.parameters())
        train, test = probe.start(k, model, optimizer)
        for t, rows in enumerate(table(train, k, count)):
            optimizer.zero_grad()
            call(model, X[rows], y[rows]).mean().backward()
            probe.step(rows, X[rows], y[rows])
            if before_step:
                before_step(model, optimizer, t)
            optimizer.step()
        probe.finish(X[test], y[test])
        models[k] = model
    return models


def decayed(inner, lr, decay):
    """AdamW: the parameters shrink first, then Adam moves them."""

    def shrink(update):
        def run(params, state, grads, t):
            return update(tree_map(lambda p: p * (1 - lr * decay), params), state, grads, t)
        return run

    return Optimizer(inner.init, shrink(inner.update), shrink(inner.smooth_update))


def nesterov(lr, momentum, decay):
    def init(params):
        return tree_map(torch.zeros_like, params)

    def update(params, state, grads, t):
        grads = tree_map(lambda g, p: g + decay * p, grads, params)
        state = tree_map(lambda v, g: momentum * v + g, state, grads)
        return tree_map(lambda p, g, v: p - lr * (g + momentum * v), params, grads, state), state

    return Optimizer(init, update)


def clipped(inner, most):
    def clip(update):
        def run(params, state, grads, t):
            norm = torch.sqrt(sum((g * g).sum() for g in grads.values()))
            factor = torch.clamp(most / (norm + 1e-6), max=1.0)
            return update(params, state, {k: factor * g for k, g in grads.items()}, t)
        return run

    return Optimizer(inner.init, clip(inner.update), clip(inner.smooth_update))


eps = 1e-12  # adam() differentiates with eps inside of the root: the same where eps is tiny
CASES = {
    "sgd": (lambda p: torch.optim.SGD(p, 0.3), lambda: sgd(0.3), {}),
    "momentum": (lambda p: torch.optim.SGD(p, 0.1, momentum=0.9, weight_decay=0.01),
                 lambda: sgd(0.1, 0.9, 0.01), {}),
    "nesterov": (lambda p: torch.optim.SGD(p, 0.1, momentum=0.8, weight_decay=0.02, nesterov=True),
                 lambda: nesterov(0.1, 0.8, 0.02), {}),
    "adam": (lambda p: torch.optim.Adam(p, 0.02, betas=(0.8, 0.99), eps=eps),
             lambda: adam(0.02, 0.8, 0.99, eps), {}),
    "adamw": (lambda p: torch.optim.AdamW(p, 0.02, weight_decay=0.1, eps=eps),
              lambda: decayed(adam(0.02, eps=eps), 0.02, 0.1), {}),
    "adamw, foreach": (
        lambda p: torch.optim.AdamW(p, 0.02, weight_decay=0.1, eps=eps, foreach=True),
        lambda: decayed(adam(0.02, eps=eps, smoothing=0.3), 0.02, 0.1), {"smoothing": 0.3}),
    "clipped": (lambda p: torch.optim.AdamW(p, 0.02, weight_decay=0.1, eps=eps),
                lambda: clipped(decayed(adam(0.02, eps=eps), 0.02, 0.1), 0.3),
                {"max_grad_norm": 0.3}),
}


@pytest.mark.parametrize("pair", [(0, 1), (3, 2)])
@pytest.mark.parametrize("case", CASES)
def test_the_reading_is_that_of_the_two_passes(data, case, pair):
    X, y = data
    make, written, options = CASES[case]
    labels = np.arange(n) // b
    probe = cvt.StreamingProbe(loss, brier, n, steps, cv=labels, seed=5, pair=pair, h=4, rounds=3,
                               **options)
    k, l = pair  # noqa: E741
    before = None
    if "max_grad_norm" in options:
        def before(model, optimizer, t):
            nn.utils.clip_grad_norm_(model.parameters(), options["max_grad_norm"])
    models = run(probe, X, y, make, before_step=before, order=[k, *({*range(K)} - set(pair)), l])

    model = network()
    start = {name: p.detach().clone() for name, p in model.named_parameters()}

    def call(function):
        class Bound(nn.Module):
            def __init__(self):
                super().__init__()
                self.model = model

            def forward(self, x, t):
                return function(self.model, x, t)

        bound = Bound()
        return lambda p, x, t: torch.func.functional_call(
            bound, {f"model.{name}": a for name, a in p.items()}, (x, t))

    batches = [table(torch.as_tensor(np.flatnonzero(labels != f)), f) for f in range(K)]
    reference = CVProbe(
        start, call(loss), call(brier), written(), X, y, steps, K,
        batches=lambda f, t: (batches[f][t], torch.full((size,), 1 / size, dtype=X.dtype)))

    def centre(x):
        return (x - x.mean()) * b / (b - 1)

    for signs, chosen, reading in zip(probe.signs, probe.chosen, probe.readings, strict=True):
        assert (signs != 0).sum() == chosen.sum() == 4
        rows = chosen.nonzero()[:, 0]
        change = centre(reference.forward(k, signs, signs != 0)[0])
        effect = reference.reverse(l, centre(signs[labels == l]), chosen != 0)
        expected = K * (K - 1) * (b / 4) ** 2 / n * float(effect[rows] @ change[rows - k * b])
        assert abs(expected) > 1e-6 and reading == pytest.approx(expected, rel=1e-8)
    for fold in range(K):  # training is not altered
        for name, p in models[fold].named_parameters():
            assert torch.allclose(p, reference.refit(fold)[name], rtol=1e-9, atol=1e-12)
    assert np.allclose(probe.losses.reshape(K, b), reference.losses.numpy(), rtol=1e-9)

    result = probe.result()
    D = reference.losses.var(dim=1).mean().item()
    assert result.ratio == pytest.approx(np.mean(probe.readings) / D)
    factor = min(max(1 + result.ratio, 1), K)
    assert result.half == pytest.approx(1.959963985 * math.sqrt(D * factor / n))
    assert result.noise_sd == pytest.approx(np.std(probe.readings, ddof=1) / math.sqrt(3) / D)
    assert result.extra_fits == 0 and result.method == "streaming"


# ------------------------------------------------------------------------- the loop around it
def plain_sgd(params):
    return torch.optim.SGD(params, 0.1)


def small(**options):
    return cvt.StreamingProbe(loss, brier, n, steps, cv=np.arange(n) // b, **options)


def test_names_and_folds_are_those_of_cross_val_ci(data):
    X, y = data
    probe = cvt.StreamingProbe(loss, brier, 43, steps, cv=K, seed=3)
    X, y = torch.cat([X, X[:3]]), torch.cat([y, y[:3]])
    run(probe, X, y, plain_sgd)
    result = probe.result(level=0.9)

    def constant(train_idx, seed):
        return lambda idx: X[idx, 0]

    other = cvt.cross_val_ci(constant, 43, cv=K, seed=3)
    assert np.array_equal(result.folds, other.folds)
    assert np.isnan(result.values).sum() == 3 and (result.folds == -1).sum() == 3
    assert probe.limit == 1 + mu_bound(K, b) and small().limit == K
    assert small(limit=2.5).limit == 2.5
    assert result.level == 0.9 and "streaming" in repr(result.to_dict())


@pytest.mark.parametrize("dtype", [torch.float32, torch.float64])
def test_dropout_schedules_and_weights_leave_training_alone(data, dtype):
    X, y = data[0].to(dtype), data[1]
    weight = 1.0 + (y == 1)

    def net():
        torch.manual_seed(7)
        return nn.Sequential(nn.Linear(d, 8), nn.GELU(), nn.Dropout(0.3), nn.Linear(8, 2)).to(dtype)

    def train(probe, fold):
        model = net()
        optimizer = torch.optim.AdamW(model.parameters(), 0.02)
        schedule = torch.optim.lr_scheduler.OneCycleLR(optimizer, 0.05, total_steps=steps)
        if probe:
            rows, test = probe.start(fold, model, optimizer)
        else:
            rows = torch.as_tensor(np.flatnonzero(np.arange(n) // b != fold))
        for batch in table(rows, fold):
            optimizer.zero_grad()
            share = weight[batch] / weight[batch].sum()
            (share * loss(model, X[batch], y[batch])).sum().backward()
            if probe:
                probe.step(batch, X[batch], y[batch], weight=share)
            optimizer.step()
            schedule.step()
        if probe:
            assert model.training
            probe.finish(X[test], y[test])
            assert model.training
        return torch.cat([p.detach().reshape(-1) for p in model.parameters()])

    probe = small()
    for fold in range(K):
        assert torch.equal(train(probe, fold), train(None, fold))
    assert all(math.isfinite(r) and r != 0 for r in probe.readings)


def test_attention_frozen_and_tied_parameters():
    vocabulary, length = 11, 6
    g = torch.Generator().manual_seed(1)
    tokens = torch.randint(0, vocabulary, (n, length), generator=g)
    label = (tokens == 3).any(1).long()

    class Tiny(nn.Module):
        def __init__(self):
            super().__init__()
            self.embed = nn.Embedding(vocabulary, 8)
            self.place = nn.Parameter(torch.randn(length, 8), requires_grad=False)
            self.block = nn.TransformerEncoderLayer(8, 2, 16, dropout=0.0, batch_first=True)
            self.read = nn.Linear(8, vocabulary, bias=False)
            self.read.weight = self.embed.weight

        def forward(self, tokens):
            return self.read(self.block(self.embed(tokens) + self.place).mean(1))[:, :2]

    def net():
        torch.manual_seed(2)
        return Tiny()

    readings = []
    for dtype in (torch.float32, torch.float64):
        probe = small()
        run(probe, tokens, label, lambda p: torch.optim.AdamW(
            [x for x in p if x.requires_grad], 0.01), net=lambda dtype=dtype: net().to(dtype))
        readings.append(probe.readings)
    assert np.all(np.isfinite(readings)) and np.all(np.asarray(readings) != 0)
    assert readings[0] == pytest.approx(readings[1], rel=0.05)


class Layers(nn.Module):
    """One of the usual layers after another, all of them smooth."""

    def __init__(self, first):
        super().__init__()
        self.embed = nn.Embedding(9, 8)
        block = {"norm_first": first, "dropout": 0.0, "batch_first": True}
        self.block = nn.TransformerEncoderLayer(8, 2, 12, activation="gelu", **block)
        self.turn = nn.GRU(8, 8, batch_first=True)
        self.look = nn.Sequential(nn.Conv1d(8, 6, 3, padding=1), nn.GroupNorm(2, 6), nn.SiLU(),
                                  nn.AvgPool1d(2), nn.Flatten(), nn.LayerNorm(18), nn.Linear(18, 2))

    def forward(self, tokens):
        x = self.block(self.embed(tokens))
        return self.look((x + self.turn(x)[0]).transpose(1, 2))


@pytest.mark.parametrize("make", [lambda p: torch.optim.SGD(p, 0.1, momentum=0.9),
                                  lambda p: torch.optim.AdamW(p, 0.01, eps=1e-4)])
@pytest.mark.parametrize("first", [False, True])
def test_the_usual_layers_follow_a_row_that_counts_a_little_more(first, make):
    """The tangent against two trainings in which some rows count a little more or less."""
    g = torch.Generator().manual_seed(4)
    X, y = torch.randint(0, 9, (24, 6), generator=g), torch.randint(0, 2, (24,), generator=g)
    test, signs = torch.arange(6), torch.zeros(24, dtype=torch.float64)
    signs[[7, 9, 16, 21]] = torch.tensor([1.0, -1.0, 1.0, 1.0], dtype=torch.float64)
    order = [6 + torch.randperm(18, generator=g)[:8] for _ in range(6)]

    def train(extra=0.0, follow=None):
        torch.manual_seed(5)
        model = Layers(first).double()
        optimizer = make(model.parameters())
        watch = follow(model, optimizer) if follow else None
        for rows in order:
            optimizer.zero_grad()
            ((1 + extra * signs[rows]) * loss(model, X[rows], y[rows])).mean().backward()
            if watch:
                weight = torch.full((len(rows),), 1 / len(rows), dtype=torch.float64)
                none = torch.zeros(1, len(rows), dtype=torch.bool)
                watch.step(rows, (X[rows], y[rows]), weight, signs[None, rows], none)
            optimizer.step()
        return watch or brier(model, X[test], y[test]).detach()

    expected = (train(1e-6) - train(-1e-6)) / 2e-6
    probe = cvt.StreamingProbe(loss, brier, 24, len(order), cv=4, smoothing=0.0)
    run = train(follow=lambda model, optimizer: _Run(probe, model, optimizer, 1))
    values, changes = run.finish((X[test], y[test]), len(test), 4)
    assert torch.allclose(values, train(), rtol=1e-9)
    assert expected.abs().max() > 1e-3
    assert torch.allclose(changes[0], expected, rtol=1e-6, atol=1e-8)


def test_memory_does_not_grow_with_the_number_of_steps(data):
    X, y = data

    def held():
        gc.collect()
        return sum(x.numel() for x in gc.get_objects() if type(x) in (torch.Tensor, nn.Parameter))

    model = network()
    optimizer = torch.optim.AdamW(model.parameters(), 0.01)
    probe = cvt.StreamingProbe(loss, brier, n, 60, cv=np.arange(n) // b)
    train, _ = probe.start(0, model, optimizer)
    sizes = []
    for t, rows in enumerate(table(train, 0, 60)):
        optimizer.zero_grad()
        loss(model, X[rows], y[rows]).mean().backward()
        probe.step(rows, X[rows], y[rows])
        optimizer.step()
        if t in (9, 59):
            del rows
            sizes.append(held())
    assert abs(sizes[1] - sizes[0]) < 200


# ------------------------------------------------------------------------- batch normalisation
class Convolutions(nn.Module):
    def __init__(self, momentum=0.1):
        super().__init__()
        self.net = nn.Sequential(
            nn.Conv2d(1, 3, 3, bias=False), nn.BatchNorm2d(3, momentum=momentum), nn.Tanh(),
            nn.Flatten(), nn.Linear(12, 5, bias=False), nn.BatchNorm1d(5, momentum=momentum),
            nn.Tanh(), nn.Linear(5, 2))

    def forward(self, x):
        return self.net(x)


BATCH_NORM = {
    "momentum": (lambda p: torch.optim.SGD(p, 0.2, momentum=0.9), 0.1),
    "adamw": (lambda p: torch.optim.AdamW(p, 0.02), 0.3),
    "cumulative": (lambda p: torch.optim.SGD(p, 0.2), None),
    "frozen": (lambda p: torch.optim.SGD(p, 0.2, momentum=0.9), 0.1),
}


@pytest.mark.parametrize("case", BATCH_NORM)
def test_batch_normalisation_follows_a_row_that_counts_a_little_more(case):
    """For PyTorch, a row that counts 1.01 times is 101 copies in a batch with 100 of the others."""
    make, momentum = BATCH_NORM[case]
    many_copies = 1000 if case == "adamw" else 100  # Adam bends where a gradient is close to zero
    g = torch.Generator().manual_seed(3)
    X = torch.randn(24, 1, 4, 4, generator=g, dtype=torch.float64)
    y = (X[:, 0, 0, 0] + 0.5 * torch.randn(24, generator=g) > 0).long()
    test, signs = torch.arange(6), torch.zeros(24, dtype=torch.float64)
    signs[[7, 9, 16, 21]] = torch.tensor([1.0, -1.0, 1.0, 1.0], dtype=torch.float64)
    order = [6 + torch.randperm(18, generator=g)[:8] for _ in range(6)]

    def train(extra=0, copies=1, follow=None):
        torch.manual_seed(5)
        model = Convolutions(momentum).double()
        optimizer = make(model.parameters())
        watch = follow(model, optimizer) if follow else None
        layers = [m for m in model.modules() if isinstance(m, nn.modules.batchnorm._BatchNorm)]
        for t, rows in enumerate(order):
            if case == "frozen" and t == 4:
                [m.eval() for m in layers]
            many = rows.repeat_interleave((copies + extra * signs[rows]).long())
            before = [m.running_var.clone() for m in layers]
            optimizer.zero_grad()
            (loss(model, X[many], y[many]).sum() / (copies * len(rows))).backward()
            for m, old, places in zip(layers, before, (4, 1), strict=True):
                if m.training:  # copies change the correction for the degrees of freedom
                    share = m.momentum or 1 / float(m.num_batches_tracked)
                    count = len(many) * places
                    biased = (m.running_var - (1 - share) * old) / share * (count - 1) / count
                    count = count / copies
                    m.running_var.copy_((1 - share) * old + share * biased * count / (count - 1))
            if watch:
                weight = torch.full((len(rows),), 1 / len(rows), dtype=torch.float64)
                none = torch.zeros(1, len(rows), dtype=torch.bool)
                watch.step(rows, (X[rows], y[rows]), weight, signs[None, rows], none)
            optimizer.step()
        return watch or model.eval()

    def scores(extra, copies=many_copies):
        model = train(extra, copies)
        with torch.no_grad():
            return brier(model, X[test], y[test])

    def slope(extra):
        return (scores(extra) - scores(-extra)) / (2 * extra / many_copies)

    expected = (4 * slope(1) - slope(2)) / 3
    probe = cvt.StreamingProbe(loss, brier, 24, len(order), cv=4, smoothing=0.0)
    run = train(follow=lambda model, optimizer: _Run(probe, model, optimizer, 1))
    values, changes = run.finish((X[test], y[test]), len(test), 4)
    assert torch.allclose(values, scores(0, 1), rtol=1e-9)
    assert expected.abs().max() > 1e-3
    assert torch.allclose(changes[0], expected, rtol=1e-3, atol=1e-6)


def normalised(dtype=torch.float64):
    # No bias before the normalisation: its gradient is zero, and Adam would enlarge the rounding.
    torch.manual_seed(7)
    parts = nn.Linear(d, 6, bias=False), nn.BatchNorm1d(6), nn.Tanh(), nn.Linear(6, 2)
    return nn.Sequential(*parts).to(torch.float32).to(dtype)


def test_batch_normalisation_leaves_training_alone(data):
    X, y = data

    def with_momentum(p):
        return torch.optim.SGD(p, 0.1, momentum=0.9)

    probe = small()
    models = run(probe, X, y, with_momentum, net=normalised)
    assert all(math.isfinite(r) and r != 0 for r in probe.readings)
    for fold, model in models.items():
        plain = normalised()
        optimizer = with_momentum(plain.parameters())
        rows = torch.as_tensor(np.flatnonzero(np.arange(n) // b != fold))
        for batch in table(rows, fold):
            optimizer.zero_grad()
            loss(plain, X[batch], y[batch]).mean().backward()
            optimizer.step()
        for name, value in plain.state_dict().items():
            assert torch.equal(value, model.state_dict()[name])
        assert "forward" not in vars(model[1])


def test_batch_normalisation_in_single_precision(data):
    readings = []
    for dtype in (torch.float32, torch.float64):
        probe = small()
        run(probe, data[0].to(dtype), data[1], lambda p: torch.optim.AdamW(p, 0.02),
            net=lambda dtype=dtype: normalised(dtype))
        readings.append(probe.readings)
    assert readings[0] == pytest.approx(readings[1], rel=1e-3)


def test_autocast_and_frozen_layers(data):
    X, y = data[0].float(), data[1]

    def frozen():
        model = normalised(torch.float32)
        model[1].eval()
        return model

    for net in (lambda: normalised(torch.float32), frozen):
        readings = []
        for enabled in (False, True):
            def short(model, x, y, enabled=enabled):
                with torch.autocast("cpu", torch.bfloat16, enabled=enabled):
                    return F.cross_entropy(model(x).float(), y, reduction="none")

            probe = cvt.StreamingProbe(short, brier, n, steps, cv=np.arange(n) // b)
            models = run(probe, X, y, plain_sgd, net=net, call=short)
            assert all(m.training and m[1].training == net()[1].training for m in models.values())
            readings.append(probe.readings)
        assert readings[0] == pytest.approx(readings[1], rel=0.1)


def test_batch_normalisation_that_cannot_be_followed_is_refused(data):
    X, y = data

    def twice(model, x, y):
        return loss(model, x, y) + loss(model, x + 1, y)

    probe = cvt.StreamingProbe(twice, brier, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="used twice in one pass"):
        run(probe, X, y, plain_sgd, net=normalised, call=twice)

    def look(model, optimizer, t):  # a look at other rows in training mode
        if t == 2:
            model(X[:8])

    with pytest.raises(ValueError, match="once per step in training mode"):
        run(small(), X, y, plain_sgd, net=normalised, before_step=look)

    def without_averages():
        model = normalised()
        model[1] = nn.BatchNorm1d(6, track_running_stats=False).double()
        return model

    with pytest.raises(ValueError, match="keeps no running averages"):
        run(small(), X, y, plain_sgd, net=without_averages)


# --------------------------------------------------------------- an error and never a wrong number
def test_early_stopping_is_refused(data):
    for order in (range(K), [3]):  # in folds that are not followed as well
        with pytest.raises(ValueError, match=f"trained for {steps - 2} steps and not for {steps}"):
            run(small(), *data, plain_sgd, count=steps - 2, order=order)


def test_a_state_that_is_no_parameter_is_refused(data):
    def spectral():
        model = network()
        nn.utils.parametrizations.spectral_norm(model[0])
        return model

    with pytest.raises(ValueError, match="training changed 0.parametrizations"):
        run(small(), *data, plain_sgd, net=spectral)


def test_a_training_that_diverges_is_refused(data):
    with pytest.raises(ValueError, match="not finite"):
        run(small(), *data, lambda p: torch.optim.SGD(p, 1e200))

    def infinite(model, x, y):
        return brier(model, x, y) / 0

    probe = cvt.StreamingProbe(loss, infinite, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="not finite"):
        run(probe, *data, plain_sgd, order=[2])


def test_a_path_that_the_optimizer_did_not_take_is_refused(data):
    def clip(model, optimizer, t):
        nn.utils.clip_grad_norm_(model.parameters(), 0.05)

    def average(model, optimizer, t):
        if t == 5:
            with torch.no_grad():
                for p in model.parameters():
                    p.mul_(0.9)

    def skip(model, optimizer, t):
        if t == 5:
            for p in model.parameters():
                p.grad = None

    for change in (clip, average, skip):
        with pytest.raises(ValueError, match="not where the optimizer should have led it"):
            run(small(), *data, plain_sgd, before_step=change)


def test_the_gradient_must_be_that_of_the_batch(data):
    def scaled(model, x, y):
        return 1024 * loss(model, x, y)

    def smoothed(model, x, y):
        return F.cross_entropy(model(x), y, reduction="none", label_smoothing=0.2)

    for call in (scaled, smoothed):
        with pytest.raises(ValueError, match="is not that of loss"):
            run(small(), *data, plain_sgd, call=call)
    X, y = data
    probe, model = small(), network()
    train, _ = probe.start(0, model, plain_sgd(model.parameters()))
    for rows in table(train, 0)[:2]:  # accumulated over two batches
        loss(model, X[rows], y[rows]).mean().backward()
    with pytest.raises(ValueError, match="Accumulated"):
        probe.step(rows, X[rows], y[rows])


@pytest.mark.parametrize("dropout", [0.0, 0.3])
def test_a_loss_that_mixes_rows_is_refused(data, dropout):
    def net():
        return nn.Sequential(nn.Dropout(dropout), network())

    def contrast(model, x, y):
        z = model(x)
        return F.cross_entropy(z - z.mean(0), y, reduction="none")

    X, y = data
    probe = cvt.StreamingProbe(contrast, brier, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="depends on the other rows"):
        run(probe, X, y, plain_sgd, net=net, call=contrast)


@pytest.mark.parametrize("cast", [torch.Tensor.bool, torch.Tensor.double])
def test_an_error_rate_is_refused(data, cast):
    def wrong(model, x, y):
        return cast(model(x).argmax(-1) != y)

    probe = cvt.StreamingProbe(loss, wrong, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="no derivative"):
        run(probe, *data, plain_sgd)


def test_other_optimizers_are_refused(data):
    for make in (torch.optim.RMSprop, lambda p: torch.optim.AdamW(p, amsgrad=True),
                 lambda p: torch.optim.SGD(p, 0.1, maximize=True)):
        with pytest.raises(ValueError, match="not supported"):
            run(small(), *data, make)
    other = network()
    with pytest.raises(ValueError, match="not in the model"):
        small().start(0, network(), plain_sgd(other.parameters()))


def test_calls_in_the_wrong_order(data):
    X, y = data
    probe, model = small(), network()
    with pytest.raises(RuntimeError, match="call start first"):
        probe.step([0], X[:1], y[:1])
    with pytest.raises(RuntimeError, match="call start first"):
        probe.finish(X, y)
    with pytest.raises(RuntimeError, match="train fold 0 first"):
        probe.start(1, model, plain_sgd(model.parameters()))
    with pytest.raises(ValueError, match="folds are 0, ..., 3"):
        probe.start(4, model, None)
    train, test = probe.start(0, model, plain_sgd(model.parameters()))
    assert len(train) == n - b and len(test) == b and not set(train.tolist()) & set(test.tolist())
    with pytest.raises(RuntimeError, match="call finish for fold 0"):
        probe.start(2, model, None)
    with pytest.raises(ValueError, match="held-out row"):
        probe.step(test[:2], X[test[:2]], y[test[:2]])
    probe = small()
    run(probe, X, y, plain_sgd, order=range(3))
    with pytest.raises(RuntimeError, match=r"folds \[3\]"):
        probe.result()


def test_wrong_shapes_and_arguments(data):
    def average(model, x, y):
        return loss(model, x, y).mean()

    probe = cvt.StreamingProbe(average, brier, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="one number per row"):
        run(probe, *data, plain_sgd, call=average)
    for order in (range(K), [2]):
        probe = cvt.StreamingProbe(loss, average, n, steps, cv=np.arange(n) // b)
        with pytest.raises(ValueError, match="one number per row"):
            run(probe, *data, plain_sgd, order=order)
    for options in ({"pair": (0, 0)}, {"pair": (0, 4)}, {"h": 11}, {"max_grad_norm": 0},
                    {"smoothing": -1}, {"rounds": 0}):
        with pytest.raises(ValueError):
            small(**options)


def test_one_round_says_nothing_about_its_noise(data):
    probe = small(rounds=1)
    run(probe, *data, plain_sgd)
    result = probe.result()
    assert math.isfinite(result.half) and math.isnan(result.noise_sd)
    assert "one reading" in str(result)


def test_equal_losses_are_reported(data):
    def flat(model, x, y):
        return 0 * brier(model, x, y) + 1

    probe = cvt.StreamingProbe(loss, flat, n, steps, cv=np.arange(n) // b)
    with pytest.raises(ValueError, match="no derivative"):
        run(probe, *data, plain_sgd)
