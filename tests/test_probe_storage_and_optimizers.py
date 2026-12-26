"""Paired probes, refits that diverge, stored updates and the damped AdamW step."""

import math

import numpy as np
import pytest

torch = pytest.importorskip("torch")

from torch.func import jvp  # noqa: E402
from torch.utils._pytree import tree_leaves  # noqa: E402

from cvtrace import cvprobe  # noqa: E402
from cvtrace.cvprobe import (  # noqa: E402
    CVProbe,
    Optimizer,
    PairedProbe,
    adam,
    compare,
    sgd,
    theorem_adamw,
    tree_map,
)

F32, F64 = torch.float32, torch.float64
LARGE = 2.**60
same = torch.testing.assert_close


# ------------------------------------------------------------------- a problem solved by hand
def toy(score, start=1., **options):
    """Two folds of two rows, one step. With the score ``p x`` the answer is D = C = 2."""
    x = torch.tensor([-1., 1., -1., 1.], dtype=F64)
    return CVProbe(x.new_tensor(start), lambda p, x, y: -p * x, score, sgd(1.), x,
                   torch.zeros_like(x), steps=1, K=2, **options)


def line(p, x, y):
    return p * x


SHIFTS = {
    "effect": lambda p, x, y: LARGE * p + 0 * x,  # every deletion moves the whole fold alike
    "level": lambda p, x, y: LARGE + 0 * p * x,
}


@pytest.mark.parametrize("kind", SHIFTS)
@pytest.mark.parametrize("mode", ["pairs", "pooled"])
def test_common_part_of_a_pair_cancels_on_every_path(kind, mode):
    a, b = toy(SHIFTS[kind]), toy(line)
    pair, options = PairedProbe(a, b), {"h": 1, "rounds": 2, "check": 0, "mode": mode}
    paths = [pair.run(**options), compare(pair.record(0, **options)),
             compare(a.record(0, **options), b.record(0, **options))]
    for r in paths:
        assert (r.D, r.C_raw, r.C, r.se) == (2., 2., 2., 1.)
        assert r.interval() == paths[0].interval()
    assert pair.refit_cross_term(2) == 2.
    # The self-check judges the size of an effect by the rounding of the two losses.
    checked = pair.run(h=1, rounds=2, check=2)
    assert math.isnan(checked.pair_correlation) and cvprobe.NO_EFFECT in checked.warnings


def test_pair_statistic_uses_the_exact_mean():
    a = toy(lambda p, x, y: LARGE + 0 * p * x)
    b = toy(lambda p, x, y: 5 + p * x)
    r = PairedProbe(a, b).run(h=1, rounds=2, check=0)
    assert r.estimate == LARGE and r.se == 1.  # the mean is LARGE - 5
    assert r.p_value(LARGE) == pytest.approx(math.erfc(5 / math.sqrt(2)), rel=1e-14)


def test_differences_of_paired_records():
    a, b = toy(SHIFTS["level"]), toy(line)
    one, two = PairedProbe(a, b), PairedProbe(b, a)
    options = {"h": 1, "rounds": 2, "check": 0}
    first, second = one.record(0, **options), two.record(0, **options)
    r = compare(first, second)  # (a - b) - (b - a) = 2 (a - b)
    assert (r.D, r.C_raw, r.n_base_fits) == (8., 8., 8)
    r = compare(first, a.record(0, **options))  # (a - b) - a = -b
    assert (r.D, r.C_raw) == (2., 2.)


def test_format_of_a_paired_record():
    pair = PairedProbe(toy(line), toy(SHIFTS["level"]))
    single, record = (p.record(0, h=1, rounds=2, check=0) for p in (pair.probes[0], pair))
    assert (single["meta"]["format"], record["meta"]["format"]) == (2, 3)
    assert record["loss"].shape == (2, 4) and record["alpha"].shape == (2, 2, 2)
    for source in (single, record):
        wrong = {**source, "meta": {**source["meta"], "format": 5 - source["meta"]["format"]}}
        with pytest.raises(ValueError, match="format"):
            compare(wrong)
    rounded = {**record, "loss": record["loss"][0] - record["loss"][1]}
    with pytest.raises(ValueError, match="damaged record"):
        compare(rounded)


# ------------------------------------------------------------------------ deletions that diverge
def exploding(**options):
    """Finite with all rows, infinite after the deletion of any single one."""
    return toy(lambda p, x, y: (1 + p) * x + torch.exp(4000 * p.square()), start=0., **options)


@pytest.mark.parametrize("paired", [False, True])
def test_infinite_refits_use_the_upper_bound(paired):
    probe = PairedProbe(exploding(), toy(line)) if paired else exploding()
    units = 2 if paired else 1
    assert probe.check_against_refits(2) == (0., 0.)
    assert math.isnan(probe.refit_cross_term(2))
    r = probe.run(rounds=2)
    assert (r.pair_correlation, r.pair_slope, r.n_extra_fits) == (0., 0., 3 * units)
    assert any("misses" in w for w in r.warnings)
    for fallback, extra in (("bound", 0), (2, 2 * 2)):
        r = probe.run(rounds=2, fallback=fallback)
        assert (r.method, r.C, r.se) == ("bound", r.C_max, r.se_upper)
        assert r.n_extra_fits == (3 + extra) * units


def test_infinite_refits_fail_the_check_of_a_record():
    record = exploding().record(0, h=1, check=2)
    assert record["learner"]["agreement"] == (0., 0.) and not record["check_true"].any()
    assert any("misses" in w for w in compare(record).warnings)
    pair = compare(record, toy(line).record(0, h=1, check=2))
    assert any(w.startswith("first record by itself: the linear") for w in pair.warnings)


def test_infinite_base_losses_are_an_error():
    probe = toy(lambda p, x, y: torch.exp(1000 * p.square()) * x)
    with pytest.raises(FloatingPointError):
        probe.run()


# ------------------------------------------------------------------------------------- a network
def network(optimizer, steps=12, n=60, dtype=F64, **options):
    g = torch.Generator().manual_seed(0)
    X = torch.randn(n, 5, generator=g, dtype=F64)
    slope = torch.tensor([1., -1., .5, 0., 0.], dtype=F64)
    y = (torch.rand(n, generator=g, dtype=F64) < torch.sigmoid(X @ slope)).to(dtype)
    params = {"W": .5 * torch.randn(5, 6, generator=g, dtype=F64), "b": torch.zeros(6, dtype=F64),
              "v": .5 * torch.randn(6, generator=g, dtype=F64)}
    params = {k: p.to(dtype) for k, p in params.items()}

    def loss(p, x, y):
        f = torch.tanh(x @ p["W"] + p["b"]) @ p["v"]
        return torch.nn.functional.softplus(f) - y * f

    return CVProbe(params, loss, loss, optimizer, X.to(dtype), y, steps, 3, **options)


MASK = {"W": 1., "b": 0., "v": 1.}


def test_damped_adamw_by_hand():
    g = torch.Generator().manual_seed(1)
    p, m, q = ({"W": torch.randn(3, 2, generator=g, dtype=F64),
                "b": torch.randn(2, generator=g, dtype=F64)} for _ in range(3))
    v = tree_map(torch.square, m)
    opt = theorem_adamw(lambda t: .1 / (1 + t), lambda t: .02 * t, {"W": 1., "b": 0.}, .8, .95,
                        .03, clip=.7, pool=.5)
    new, (first, second) = opt.update(p, (m, v), q, 2)
    size = sum(float((a**2).sum()) for a in q.values())
    for key in p:
        grad = q[key] * .7 / math.sqrt(.49 + size)
        a, s = .8 * m[key] + .2 * grad, .95 * v[key] + .05 * grad**2
        same(first[key], a)
        same(second[key], s)
        a, s = a / (1 - .8**3), s / (1 - .95**3)
        move = a / torch.sqrt(s + .25 * s.mean() + .03**2) + .04 * (key == "W") * p[key]
        same(new[key], p[key] - .1 / 3 * move)


def test_damped_adamw_approaches_the_step_of_torch():
    theirs = torch.tensor([.3, -2., 1.], dtype=F64, requires_grad=True)
    ours, opt = theirs.detach().clone(), theorem_adamw(.05, .1, b1=.8, b2=.9, eps=1e-12)
    state, torch_step = opt.init(ours), torch.optim.AdamW([theirs], .05, (.8, .9), 1e-12, .1)
    for t in range(5):
        grad = torch.tensor([1., -.5, .2], dtype=F64) * (t + 1)
        ours, state = opt.update(ours, state, grad, t)
        theirs.grad = grad.clone()
        torch_step.step()
    same(ours, theirs.detach(), rtol=1e-11, atol=1e-13)


def test_damped_adamw_is_smooth_where_adam_is_not():
    opt, z = theorem_adamw(.3, eps=1e-2), torch.zeros(3, dtype=F64)
    # At a gradient of zero the first step has the derivative -lr / eps.
    slope = jvp(lambda q: opt.update(z, (z, z), q, 0)[0], (z,), (z + 1,))[1]
    same(slope, z - 30.)


def deletion_error(optimizer):
    probe = network(optimizer, steps=12, n=240)
    wrong = size = 0.
    for fold, j in ((0, 90), (0, 200), (1, 10), (1, 239), (2, 5), (2, 100)):
        one = torch.zeros(240, dtype=F64)
        one[j] = 1.
        true = probe._losses_now(fold) - probe._losses_without(fold, j)
        wrong += float((probe.forward(fold, one, one.bool())[0] - true).square().sum())
        size += float(true.square().sum())
    return math.sqrt(wrong / size)


def test_damped_adamw_is_differentiated_as_it_is_trained():
    def rate(t):
        return .05 * min((t + 1) / 3, (12 - t) / 9)

    damped = deletion_error(theorem_adamw(rate, .01, MASK, eps=.1, clip=1.))
    assert damped < .05 < deletion_error(adam(rate))
    r = network(theorem_adamw(rate, .01, MASK, eps=.1, clip=1.)).run()
    assert r.adjoint_error < 1e-9


@pytest.mark.parametrize("options", [
    {"b1": 1.}, {"b2": -.1}, {"eps": 0.}, {"pool": -1.}, {"clip": 0.}, {"clip": math.inf},
    {"wd": -1.}, {"lr": -1.},
])
def test_damped_adamw_parameters(options):
    with pytest.raises(ValueError):
        theorem_adamw(**{"lr": .1, **options})


def test_existing_optimizers_keep_their_interface():
    fields = Optimizer._fields
    assert fields[:6] == ("init", "update", "smooth_update", "adjoint", "step_size", "momentum")
    assert adam(.1).adjoint is None and sgd(.1).rewind is None
    assert "theorem_adamw" in cvprobe.__all__


# ------------------------------------------------------------------------------- stored updates
STORED = {
    "momentum": sgd(.3, .9, .01), "adam": adam(.02),
    "damped": theorem_adamw(.02, .01, MASK, eps=.05, clip=1.),
}


@pytest.mark.parametrize("name", STORED)
@pytest.mark.parametrize("every,device", [(12, None), (5, "cpu")])
def test_stored_updates_reproduce_both_passes(name, every, device):
    full = network(STORED[name])
    short = network(STORED[name], store_every=every, store_device=device, store_updates=True)
    kept = [t for t, x in enumerate(short._path[0]) if not isinstance(x, cvprobe._Update)]
    assert kept == sorted({0, 1, 2, *range(0, 12, every), 12})
    assert torch.equal(full.losses, short.losses)
    mask = torch.zeros(60, dtype=torch.bool)
    mask[[25, 41]] = True
    one = mask.to(F64)
    weights = torch.linspace(-1, 1, 20, dtype=F64)
    for _ in range(2):  # a pass does not depend on those made before it
        assert torch.equal(full.forward(0, one, mask)[0], short.forward(0, one, mask)[0])
        back = short.reverse(0, weights, mask)
        same(back, full.reverse(0, weights, mask), rtol=1e-5, atol=1e-12)
        assert torch.equal(back, short.reverse(0, weights, mask))
        short.forward(1, 0 * one, 0 * mask > 0)
    a, b = full.run(check=1), short.run(check=1)
    assert b.C == pytest.approx(a.C, rel=1e-4) and b.adjoint_error < 1e-4


def test_stored_updates_use_a_narrow_type():
    probe = network(adam(.02), dtype=F32, store_every=12, store_updates=True)
    leaves = tree_leaves([x.small for x in probe._path[0] if isinstance(x, cvprobe._Update)])
    assert leaves and {a.dtype for a in leaves} == {torch.float16}
    assert probe.run(check=1).adjoint_error < .01


def test_walking_back_keeps_the_moments_consistent():
    """An error of one gradient must not leave a momentum without a second moment."""
    b1, b2 = .9, .999
    opt = adam(.1)
    grads = [torch.tensor([1., 1e-3, 0.], dtype=F64) * s for s in (1., .5, 1e-3, 1.)]
    p = torch.zeros(3, dtype=F64)
    states = [opt.init(p)]
    for t, g in enumerate(grads):
        states.append(opt.update(p, states[-1], g, t)[1])
    for t in (3, 2, 1, 0):  # exact gradients return the exact states
        m, v = opt.rewind(states[t + 1], grads[t], t)
        same((m, v), states[t], rtol=1e-9, atol=1e-15)
    m, v = opt.rewind(states[4], 1.5 * grads[3], 3)
    plain = (states[4][1] - (1 - b2) * (1.5 * grads[3])**2) / b2
    assert plain.min() < 0  # subtraction alone gives a negative second moment
    floor = m**2 * (1 - b2) / ((1 - b1) * (1 - b1**3))
    assert bool((v >= floor * (1 - 1e-12)).all()) and bool(((v > 0) | (m == 0)).all())
    # The bound holds with equality after the first step and is never violated later.
    for t in range(1, 5):
        m, v = states[t]
        floor = m**2 * (1 - b2) / ((1 - b1) * (1 - b1**t))
        assert bool((v >= floor * (1 - 1e-12)).all())
    same(states[1][1], states[1][0]**2 * (1 - b2) / (1 - b1)**2)


def test_stored_updates_need_a_way_back():
    plain = adam(.1)
    for optimizer in (plain._replace(rewind=None), adam(.1, b1=0.)):
        with pytest.raises(ValueError, match="rewind"):
            network(optimizer, store_every=4, store_updates=True)
    with pytest.raises(ValueError, match="boolean"):
        network(plain, store_updates=1)


def test_pairs_accept_stored_updates():
    a, b = network(adam(.02)), network(adam(.01))
    c, d = (network(adam(r), store_every=6, store_updates=True) for r in (.02, .01))
    options = {"h": 4, "rounds": 2, "check": 0}
    x, z = PairedProbe(a, b).run(**options), PairedProbe(c, d).run(**options)
    assert z.D == x.D and z.C_raw == pytest.approx(x.C_raw, rel=1e-4)
    assert np.isfinite(z.se)
