"""``cvtrace.torch``: the interval of ``echo_bar`` for any training code, batches in place."""

import json
import random
import subprocess
import sys
import types
import warnings
from pathlib import Path

import numpy as np
import pytest

torch = pytest.importorskip("torch")

import cvtrace.torch as cvt  # noqa: E402
from cvtrace import (  # noqa: E402
    echo_bar,
    group_units,
    mu_bound,
    swap_bar,
    unit_fit,
    unit_losses,
)
from cvtrace.torch import blackbox  # noqa: E402
from cvtrace.torch.rows import TrainRows, _calling  # noqa: E402

pytestmark = pytest.mark.filterwarnings("ignore:the reading of the covariance is mostly noise")
nn, F = torch.nn, torch.nn.functional
DataLoader, TensorDataset = torch.utils.data.DataLoader, torch.utils.data.TensorDataset
n, d = 60, 6


@pytest.fixture(autouse=True)
def one_thread():
    before = torch.get_num_threads()
    torch.set_num_threads(1)
    yield
    torch.set_num_threads(before)


@pytest.fixture(scope="module")
def data():
    generator = torch.Generator().manual_seed(0)
    X = torch.randn(n, d, generator=generator)
    y = (torch.rand(n, generator=generator) < torch.sigmoid(2 * X[:, 0])).long()
    return X, y


def network():
    return nn.Sequential(nn.Linear(d, 8), nn.BatchNorm1d(8), nn.ReLU(), nn.Dropout(0.2),
                         nn.Linear(8, 2))


def make_train_fn(X, y, loader, epochs=3, seen=None):
    """A usual loop: batch normalisation, dropout, momentum, a schedule and early stopping."""

    def train_fn(train_idx, seed):
        if seen is not None:
            seen.append((np.asarray(train_idx).copy(), seed))
        model = network()
        optimizer = torch.optim.SGD(model.parameters(), lr=0.1, momentum=0.9)
        schedule = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, epochs)
        batches, validation = loader(train_idx, seed)
        best = float("inf")
        for _ in range(epochs):
            model.train()
            for a, b in batches:
                optimizer.zero_grad()
                F.cross_entropy(model(a), b).backward()
                optimizer.step()
            schedule.step()
            model.eval()
            with torch.no_grad():
                error = sum(F.cross_entropy(model(a), b, reduction="sum") for a, b in validation)
            if error >= best:
                break
            best = error

        def eval_fn(idx):
            with torch.no_grad():
                return F.cross_entropy(model(X[idx]), y[idx], reduction="none")

        return eval_fn

    return train_fn


def with_drop_rows(X, y):
    def loader(train_idx, seed):
        rows = cvt.DropRows(TensorDataset(X, y), train_idx)
        train, validation = torch.utils.data.random_split(
            rows, [0.8, 0.2], generator=torch.Generator().manual_seed(seed))
        batches = DataLoader(train, batch_size=8, shuffle=True, drop_last=True)
        return batches, DataLoader(validation)

    return loader


# ---------------------------------------------------------------------------- rows and batches
def test_importing_the_package_does_not_load_torch():
    code = "import sys, cvtrace; assert not {'torch', 'cvtrace.torch'} & set(sys.modules)"
    subprocess.run([sys.executable, "-c", code], check=True, cwd=Path(__file__).parents[1] / "src")


@pytest.mark.parametrize("tool", ["DropRows", "two workers", "random_split", "masked_sampler"])
def test_every_batch_keeps_its_place_when_rows_are_left_out(tool):
    full = np.arange(3, 103)
    kept = np.random.default_rng(1).random(100) > 0.2
    data = TensorDataset(torch.arange(200))

    def batches(train_idx):
        generator = torch.Generator().manual_seed(5)
        if tool == "masked_sampler":
            loader = DataLoader(data, batch_sampler=cvt.masked_sampler(train_idx, 8, seed=5))
        else:
            rows = cvt.DropRows(data, train_idx)
            if tool == "random_split":
                rows = torch.utils.data.random_split(rows, [70, 30], generator=generator)[0]
            loader = DataLoader(rows, batch_size=8, shuffle=True, generator=generator,
                                num_workers=2 if tool == "two workers" else 0)
        return [batch[0].tolist() for _ in range(3) for batch in loader], len(loader)

    complete, steps = batches(TrainRows.of(full, np.ones(100, dtype=bool)))
    holes, same = batches(TrainRows.of(full, kept))
    left = set(full[kept])
    assert steps == same and len(complete) == len(holes) == 3 * steps
    assert complete[:steps] != complete[steps : 2 * steps]  # every epoch has a new order
    for whole, rest in zip(complete, holes, strict=True):
        assert rest == [row for row in whole if row in left]


def test_without_removed_rows_the_batches_are_those_of_a_subset(data):
    train_idx = np.arange(10, 50)
    loaders = (DataLoader(kind(TensorDataset(*data), train_idx), batch_size=7, shuffle=True,
                          generator=torch.Generator().manual_seed(3))
               for kind in (cvt.DropRows, torch.utils.data.Subset))
    for ours, theirs in zip(*loaders, strict=True):
        assert all(torch.equal(a, b) for a, b in zip(ours, theirs, strict=True))


def test_a_batch_that_lost_all_rows_shows_the_next_row_that_is_left():
    rows = TrainRows.of(np.arange(6), np.array([True, False, False, True, True, False]))
    data = TensorDataset(torch.arange(6))
    batches = [b[0].tolist() for b in DataLoader(cvt.DropRows(data, rows), batch_size=1)]
    assert batches == [[0], [3], [3], [3], [4], [0]]
    assert list(cvt.masked_sampler(rows, 2, shuffle=False)) == [[0], [3], [4]]
    assert list(cvt.masked_sampler(rows, 4, shuffle=False, drop_last=True)) == [[0, 3]]
    with pytest.raises(ValueError, match="no training row is left"):
        cvt.DropRows(data, TrainRows.of(np.arange(3), np.zeros(3, dtype=bool)))


@pytest.mark.parametrize("weights", [False, True])
@pytest.mark.parametrize("batched", [False, True])
def test_rows_left_out_are_never_read(weights, batched):
    class Watched(torch.utils.data.Dataset):
        def __init__(self):
            self.read = []

        def __getitem__(self, i):
            self.read.append(i)
            return torch.tensor(float(i))

        if batched:
            def __getitems__(self, rows):
                return [self[i] for i in rows]

    data, kept = Watched(), np.arange(20) % 3 > 0
    rows = cvt.DropRows(data, TrainRows.of(np.arange(20), kept), weights=weights)
    batches = list(DataLoader(rows, batch_size=5))
    assert set(data.read) == set(np.flatnonzero(kept))
    if weights:
        assert all(len(x) == len(w) == 5 and w.dtype == torch.float32 for x, w in batches)
        assert torch.equal(torch.cat([w for _, w in batches]), torch.tensor(kept).float())
    else:
        assert torch.cat(batches).tolist() == np.flatnonzero(kept).tolist()
    assert len(rows) == 20
    assert (rows[0][0] if weights else rows[0]) == 1.0


def test_blanks_and_weights_keep_the_size_of_every_batch_and_the_masks_of_dropout(data):
    """Without dropout all ways to leave a row out agree."""
    X, y = data
    full, items = np.arange(12, n), [{"x": a, "labels": b} for a, b in zip(X, y, strict=True)]
    kept = np.random.default_rng(6).random(len(full)) > 0.2
    everything = np.ones(len(full), dtype=bool)

    def train(way, kept, dropout):
        train_idx, sizes, masks = TrainRows.of(full, kept), [], []
        torch.manual_seed(1)
        model = nn.Sequential(nn.Linear(d, 8), nn.Dropout(dropout), nn.ReLU(), nn.Linear(8, 2))
        model[1].register_forward_hook(lambda _, x, out: masks.append((out / x[0]).round()))
        optimizer = torch.optim.SGD(model.double().parameters(), 0.2)
        options = {"short": {}, "weights": {"weights": True},
                   "blank": {"blank": lambda item: {**item, "labels": torch.tensor(-100)}}}
        if way == "sampler":
            batches = cvt.masked_sampler(train_idx, 8, seed=2, weights=True)
        else:
            batches = DataLoader(cvt.DropRows(items, train_idx, **options[way]), 8, shuffle=True,
                                 generator=torch.Generator().manual_seed(2))
        for batch in batches:
            weight, a = None, batch
            if way == "sampler":
                a, weight = {"x": X[batch[0]], "labels": y[batch[0]]}, batch[1]
            elif way == "weights":
                a, weight = batch
            losses = F.cross_entropy(model(a["x"].double()), a["labels"], reduction="none")
            counted = a["labels"] != -100 if weight is None else weight
            sizes.append(len(losses))
            optimizer.zero_grad()
            ((counted * losses).sum() / counted.sum()).backward()
            optimizer.step()
        flat = torch.cat([p.detach().reshape(-1) for p in model.parameters()])
        return flat, sizes, masks

    short, sizes, _ = train("short", kept, 0.0)
    assert min(sizes) < 8
    for way in ("weights", "blank", "sampler"):
        whole, sizes, _ = train(way, kept, 0.0)
        assert sizes == [8] * 6
        if way != "sampler":  # which draws other batches
            assert torch.allclose(whole, short, rtol=1e-12)
        for mask, same in zip(*(train(way, x, 0.5)[2] for x in (kept, everything)), strict=True):
            assert torch.equal(mask, same) and set(mask.unique().tolist()) == {0, 2}


def test_a_batch_of_blanks_gets_a_row_of_its_own():
    rows = TrainRows.of(np.arange(6), np.array([True, False, False, False, True, True]))
    items = [{"x": i, "labels": i % 2} for i in range(6)]
    data = cvt.DropRows(items, rows, blank=lambda item: {**item, "labels": -100})
    batches = [(b["x"].tolist(), b["labels"].tolist()) for b in DataLoader(data, batch_size=2)]
    assert batches == [([0, 4], [0, -100]), ([4], [0]), ([4, 5], [0, 1])]
    assert list(cvt.masked_sampler(rows, 2, shuffle=False, weights=True))[1][1].tolist() == [0, 0]
    for options in ({"weights": True, "blank": dict}, {"blank": -100}):
        with pytest.raises(ValueError, match="blank must be a function"):
            cvt.DropRows(items, rows, **options)


def test_train_idx_is_an_array_and_copies_of_it_are_understood():
    rows = TrainRows.of(np.arange(10), np.arange(10) != 4)
    assert isinstance(rows, np.ndarray) and rows.tolist() == [0, 1, 2, 3, 5, 6, 7, 8, 9]
    assert rows[:3].full is None and rows.copy().kept is None
    data = TensorDataset(torch.arange(10))
    with _calling(rows) as call:
        assert not call.asked
        for copy in (rows, rows.tolist(), torch.as_tensor(np.asarray(rows)), rows.copy()):
            assert len(cvt.DropRows(data, copy)) == 10
        assert call.asked
        with pytest.raises(ValueError, match="random_split"):
            cvt.DropRows(data, rows[:5])
        with pytest.raises(ValueError, match="random_split"):
            cvt.masked_sampler(np.random.default_rng(0).permutation(rows), 4)
    assert len(cvt.DropRows(data, rows.tolist())) == 9  # outside: these are all rows
    with pytest.raises(ValueError, match="row numbers"):
        cvt.DropRows(data, [0.5, 1.0])


# -------------------------------------------------------------------------------- the interval
def on_rows(eval_fn, rows):
    """Losses of the held-out rows in their places.  The last bit may depend on the batch."""
    losses = np.zeros(n)
    losses[rows] = eval_fn(rows).double().numpy()
    return losses


def weighted_fit(train_fn, result, seeds):
    """The same training as a function of zeros and ones, written without the module."""
    fold = result.folds

    def fit(w):
        fold_out = next(k for k in range(fold.max() + 1) if not w[fold == k].any())
        full = np.flatnonzero(fold != fold_out)
        torch.manual_seed(seeds[fold_out])
        eval_fn = train_fn(TrainRows.of(full, w[full] > 0), seeds[fold_out])
        return on_rows(eval_fn, np.flatnonzero(fold == fold_out))

    return fit


@pytest.mark.parametrize("extra_fits", [2, 4])
def test_the_interval_is_that_of_echo_bar_bit_for_bit(data, extra_fits):
    seen = []
    train_fn = make_train_fn(*data, with_drop_rows(*data), seen=seen)
    result = cvt.cross_val_ci(train_fn, n, extra_fits=extra_fits, seed=3)
    seeds = [seed for _, seed in seen[:5]]
    assert len(set(seeds)) == 5 and {seed for _, seed in seen} == set(seeds)
    bar = echo_bar(weighted_fit(train_fn, result, seeds), result.folds, rounds=extra_fits // 2,
                   seed=3, limit=1 + mu_bound(5, n // 5))
    assert (result.score, result.low, result.high) == (bar["estimate"], bar["low"], bar["high"])
    assert (result.ratio, result.noise_sd) == (bar["ratio"], bar["noise_sd"])
    assert result.half == pytest.approx(bar["half"], rel=1e-12)
    usual = bar["conventional_half"]
    assert result.usual_interval == (bar["estimate"] - usual, bar["estimate"] + usual)
    assert result.extra_fits == bar["models"] - 5 == extra_fits
    # The held-out losses are those of the fold models, and rows were left out of the extra ones.
    assert np.mean(result.values) == pytest.approx(result.score, rel=1e-12)
    assert [len(rows) for rows, _ in seen[:5]] == [48] * 5
    assert all(len(rows) < 48 for rows, _ in seen[5 : 5 + extra_fits])


def test_groups_are_kept_together_and_counted_as_observations(data):
    X, y = data
    groups = np.random.default_rng(2).integers(0, 25, n)
    seen = []
    train_fn = make_train_fn(X, y, with_drop_rows(X, y), seen=seen)
    result = cvt.cross_val_ci(train_fn, n, cv=4, groups=groups, seed=1)
    unit = group_units(groups)
    assert all(len(set(result.folds[unit == u])) == 1 for u in range(unit.max() + 1))
    assert len(seen) == 6

    units = unit.max() + 1
    of_unit = np.array([result.folds[unit == u][0] for u in range(units)])
    scored = np.flatnonzero(of_unit >= 0)
    assert units - len(scored) == units % 4
    place = np.full(units, -1)
    place[scored] = np.arange(len(scored))
    seeds = {}
    for rows, seed in seen[:4]:
        seeds[(set(range(4)) - set(result.folds[rows])).pop()] = seed

    def fit_rows(w):
        fold_out = next(k for k in range(4) if not w[result.folds == k].any())
        full = np.flatnonzero(result.folds != fold_out)
        kept = (w[full] > 0) | (result.folds[full] < 0)
        torch.manual_seed(seeds[fold_out])
        eval_fn = train_fn(TrainRows.of(full, kept), seeds[fold_out])
        return on_rows(eval_fn, np.flatnonzero(result.folds == fold_out))

    fold = of_unit[scored]
    bar = echo_bar(unit_fit(fit_rows, place[unit], fold), fold, seed=1,
                   limit=1 + mu_bound(4, len(scored) // 4))
    assert (result.low, result.high, result.ratio) == (bar["low"], bar["high"], bar["ratio"])


@pytest.mark.parametrize("n, groups", [(n, None), (n - 2, None), (n, np.arange(n) // 3)],
                         ids=["rows", "rows left over", "groups"])
def test_one_new_fold_is_swap_bar(data, n, groups):
    x, seen = data[0][:n, 0].double().numpy(), []

    def train_fn(train_idx, seed):
        rows = np.asarray(train_idx)
        seen.append((rows, seed))
        return lambda idx: (x[idx] - x[rows].mean()) ** 2

    result = cvt.cross_val_ci(train_fn, n, extra_fits=1, groups=groups, seed=4)
    assert (result.method, result.extra_fits, result.fold_fits) == ("new_fold", 1, 5)
    assert len(seen) == 6 and len({seed for _, seed in seen}) == 6  # a new fold has a new seed
    again = np.full(n, -1)
    again[np.setdiff1d(np.arange(n), seen[5][0])] = 0
    assert (again == 0).sum() == n // 5
    losses = np.stack([result.values, (x - x[seen[5][0]].mean()) ** 2])
    folds = np.stack([result.folds, again])
    if groups is not None:
        assert all(len(set(again[groups == g])) == 1 for g in range(20))
        losses = np.stack([unit_losses(row, groups, result.score) for row in losses])
        folds = folds[:, ::3]
    bar = swap_bar(losses, folds)
    assert result.interval == pytest.approx((bar["low"], bar["high"]))
    assert "a new fold" in str(result)


def test_rows_left_over_train_every_model_and_are_not_scored(data):
    seen = []
    train_fn = make_train_fn(*data, with_drop_rows(*data), seen=seen)
    result = cvt.cross_val_ci(train_fn, n - 2)
    assert np.bincount(result.folds + 1).tolist() == [3, 11, 11, 11, 11, 11]
    spare = np.flatnonzero(result.folds < 0)
    assert all(np.isin(spare, rows).all() for rows, _ in seen) and len(seen) == 7
    assert np.isnan(result.values[spare]).all() and np.isfinite(result.values).sum() == 55
    # Folds that are given may differ by one row as well.
    label = np.arange(n - 2) % 5
    result = cvt.cross_val_ci(train_fn, n - 2, cv=label)
    assert np.array_equal(result.folds[result.folds >= 0], label[result.folds >= 0])
    assert (result.folds < 0).sum() == 3


def test_two_identical_fits_are_equal_bit_for_bit(data):
    seen = []
    train_fn = make_train_fn(*data, with_drop_rows(*data), seen=seen)
    noise = cvt.refit_noise(train_fn, n)
    assert (noise.change, noise.relative, noise.noise_sd) == (0, 0, 0)
    assert "identical losses" in str(noise)
    assert np.array_equal(seen[0][0], seen[1][0]) and seen[0][1] == seen[1][1]


def test_a_row_left_out_has_no_way_into_the_model(data):
    """Its features are nan: one use, in a loss or in batch statistics, would spoil every weight."""
    X, y = data
    full = np.arange(12, n)
    kept = np.random.default_rng(4).random(len(full)) > 0.15
    broken = X.clone()
    broken[full[~kept]] = float("nan")
    losses = []
    for features in (X, broken):
        torch.manual_seed(0)
        train_fn = make_train_fn(features, y, with_drop_rows(features, y))
        losses.append(train_fn(TrainRows.of(full, kept), 0)(np.arange(12)))
    assert torch.equal(*losses) and torch.isfinite(losses[0]).all()


def test_the_noise_of_training_raises_the_alarm(data):
    x, outside = data[0][:, 0].numpy(), np.random.default_rng(0)

    def noisy(size):
        def train_fn(train_idx, seed):
            mean = x[train_idx].mean()
            return lambda idx: (x[idx] - mean) ** 2 + size * outside.standard_normal(len(idx))

        return train_fn

    with warnings.catch_warnings():
        warnings.simplefilter("error")
        quiet = cvt.refit_noise(noisy(1e-3), n)
    assert 0 < quiet.noise_sd < 0.01
    with pytest.warns(RuntimeWarning, match="deterministic"):
        loud = cvt.refit_noise(noisy(3.0), n)
    assert loud.relative > 0.5 and loud.noise_sd > blackbox.CLEAR
    with pytest.warns(RuntimeWarning, match="mostly noise"):
        result = cvt.cross_val_ci(noisy(3.0), n, seed=2)
    assert result.noise_sd > blackbox.NOISY
    assert any("DropRows" in note for note in result.notes)  # it asked for no batches
    assert "mostly noise" in str(result) and "extra_fits=4" in str(result)
    for weights in (False, True):  # with batches that keep their size there is no such advice
        def with_tool(train_idx, seed, weights=weights):
            cvt.masked_sampler(train_idx, 8, weights=weights)
            return noisy(3.0)(train_idx, seed)

        with pytest.warns(RuntimeWarning, match="mostly noise"):
            notes = cvt.cross_val_ci(with_tool, n, seed=2).notes
        assert any("dropout" in note for note in notes) is not weights
    # The interval never exceeds its largest possible length.
    assert result.widening <= np.sqrt(1 + mu_bound(5, n // 5)) * (1 + 1e-9)


def test_the_predicted_noise_is_the_noise_that_echo_bar_reports():
    K, b, relative = 5, 40, 0.5
    rng, found = np.random.default_rng(1), []
    fold = np.arange(K * b) % K
    for seed in range(300):
        base, calls = rng.standard_normal(K * b), []

        def fit(w, base=base, calls=calls):
            calls.append(1)
            return base + relative * (len(calls) > K) * rng.standard_normal(K * b)

        bar = echo_bar(fit, fold, seed=seed)
        found.append((bar["ratio"], bar["noise_sd"]))
    ratio, noise = np.array(found).T
    predicted = blackbox._reading_noise(relative, K, b, 1)
    assert predicted == pytest.approx(np.sqrt(np.mean(noise**2)), rel=0.15)
    assert predicted == pytest.approx(ratio.std(), rel=0.25)  # and it is what the readings do


def test_the_global_generators_are_restored(data):
    train_fn = make_train_fn(*data, with_drop_rows(*data))
    random.seed(1), np.random.seed(2), torch.manual_seed(3)
    expected = random.random(), np.random.rand(), float(torch.rand(()))
    random.seed(1), np.random.seed(2), torch.manual_seed(3)
    cvt.cross_val_ci(train_fn, n)
    assert (random.random(), np.random.rand(), float(torch.rand(()))) == expected


def test_zero_one_losses_that_never_err_get_the_certificate():
    result = cvt.cross_val_ci(lambda rows, seed: lambda idx: torch.zeros(len(idx), dtype=bool), n)
    assert result.method == "certificate" and result.score == result.low == 0 < result.high < 1
    assert result.widening == float("inf")
    with pytest.warns(RuntimeWarning, match="loss_bounds"):
        unknown = cvt.cross_val_ci(lambda rows, seed: lambda idx: torch.zeros(len(idx)), n)
    assert unknown.interval == (-np.inf, np.inf) and unknown.to_dict()["low"] is None
    known = cvt.cross_val_ci(lambda rows, seed: lambda idx: np.zeros(len(idx)), n,
                             loss_bounds=(0, 1))
    assert known.high == result.high


def test_the_result_prints_and_goes_to_json(data):
    result = cvt.cross_val_ci(make_train_fn(*data, with_drop_rows(*data)), n)
    text = str(result)
    assert "95% interval" in text and "usual error bar" in text and "2 extra" in text
    assert repr(result).startswith("CrossValCI(loss=")
    record = json.loads(json.dumps(result.to_dict()))
    assert record["low"] == result.low and record["extra_fits"] == 2
    assert np.mean(record["fold_scores"]) == pytest.approx(result.score)
    assert result.interval == (result.low, result.high)
    assert result.widening == pytest.approx(result.half * 2 / np.ptp(result.usual_interval))


@pytest.mark.parametrize(
    "options, message",
    [
        ({"extra_fits": 0}, "extra_fits"),
        ({"extra_fits": 3}, "1 or even"),
        ({"cv": 40}, "at least 80 rows"),
        ({"cv": np.arange(n) // 25}, "one size"),
        ({"cv": np.arange(n - 1) % 5}, "one label per row"),
        ({"cv": np.arange(n) % 5, "groups": np.arange(n) // 2}, "split between folds"),
        ({"groups": np.arange(n - 1)}, "one identifier"),
        ({"groups": np.arange(n) // 10}, "at least 10 groups"),
        ({"seed": -1}, "seed"),
    ],
)
def test_bad_arguments_are_refused_before_anything_is_trained(options, message):
    with pytest.raises(ValueError, match=message):
        cvt.cross_val_ci(lambda *_: pytest.fail("trained"), n, **options)


@pytest.mark.parametrize(
    "answer, error, message",
    [
        (torch.zeros(3), TypeError, "must return a function"),
        (nn.Linear(d, 1), TypeError, "must return a function.*not Linear.*reduction='none'"),
        (lambda idx: torch.zeros(()), ValueError, "one loss per row"),
        (lambda idx: torch.zeros(len(idx), 1), ValueError, "one loss per row"),
        (lambda idx: torch.full((len(idx),), float("nan")), ValueError, "not finite"),
    ],
)
def test_bad_answers_are_refused(answer, error, message):
    with pytest.raises(error, match=message):
        cvt.cross_val_ci(lambda train_idx, seed: answer, n)


def test_a_training_function_without_a_seed_is_told_what_it_gets():
    with pytest.raises(TypeError, match=r"train_fn\(train_idx, seed\)"):
        cvt.cross_val_ci(lambda train_idx: pytest.fail("trained"), n)


@pytest.mark.parametrize("extra", [1, 2])
def test_the_printout_names_what_was_measured(extra):
    right = np.random.default_rng(0).random(n) < 0.7

    def train_fn(train_idx, seed):
        return lambda idx: right[idx]

    named = cvt.cross_val_ci(train_fn, n, extra_fits=extra, metric="accuracy")
    assert str(named).startswith("accuracy 0.") and named.greater_is_better
    assert str(cvt.cross_val_ci(train_fn, n, extra_fits=extra)).startswith("loss 0.")
    assert str(cvt.cross_val_ci(train_fn, n, extra_fits=extra, metric="cost")).startswith("cost 0.")


# ------------------------------------------------------------------------ Hugging Face Trainer
class FakeTrainer:
    """The part of ``transformers.Trainer`` that is used, around a linear model."""

    def __init__(self, train_dataset, seed, classes):
        self.train_dataset, self.classes = train_dataset, classes
        torch.manual_seed(seed)
        self.model = nn.Linear(d, 2 if classes else 1)

    def _get_eval_sampler(self, dataset):
        return torch.utils.data.RandomSampler(dataset)  # an order that is not that of the rows

    def train(self):
        optimizer = torch.optim.AdamW(self.model.parameters(), lr=0.05)
        for x, y in DataLoader(self.train_dataset, batch_size=8, shuffle=True):
            out = self.model(x)
            loss = F.cross_entropy(out, y) if self.classes else F.mse_loss(out[:, 0], y.float())
            optimizer.zero_grad()
            loss.backward()
            optimizer.step()

    def predict(self, dataset):
        batches = list(DataLoader(dataset, batch_size=7, sampler=self._get_eval_sampler(dataset)))
        x, y = (torch.cat(parts) for parts in zip(*batches, strict=True))
        labels = y if self.classes else y.float()
        with torch.no_grad():
            out = self.model(x).numpy()
        return types.SimpleNamespace(predictions=out, label_ids=labels.numpy())


@pytest.mark.parametrize("classes", [True, False])
def test_the_trainer_route_is_the_same_training_and_the_same_rows(data, classes):
    X, y = data
    made = []

    def make_trainer(train_dataset, seed):
        made.append(train_dataset)
        return FakeTrainer(train_dataset, seed, classes)

    fit = cvt.trainer_fit(make_trainer, TensorDataset(X, y))
    result = cvt.cross_val_ci(fit, n)
    assert len(made) == 7 and all(len(rows) == 48 for rows in made)

    def by_hand(train_idx, seed):
        trainer = FakeTrainer(cvt.DropRows(TensorDataset(X, y), train_idx), seed, classes)
        trainer.train()

        def eval_fn(idx):
            with torch.no_grad():
                out = trainer.model(X[idx]).double()
            if classes:
                return F.cross_entropy(out, y[idx], reduction="none")
            return (out[:, 0] - y[idx]) ** 2

        return eval_fn

    again = cvt.cross_val_ci(by_hand, n)
    assert np.array_equal(result.values, again.values) and result.interval == again.interval
    if classes:  # without dropout it makes no difference how a row is left out
        blanks = cvt.trainer_fit(make_trainer, TensorDataset(X, y),
                                 blank=lambda item: (item[0], torch.tensor(-100)))
        assert cvt.cross_val_ci(blanks, n).interval == pytest.approx(result.interval, rel=1e-4)


def test_the_trainer_route_explains_what_is_wrong(data):
    dataset = TensorDataset(*data)

    def missing(train_dataset, seed):
        raise ModuleNotFoundError("No module named 'transformers'", name="transformers")

    with pytest.raises(ModuleNotFoundError, match="pip install transformers"):
        cvt.cross_val_ci(cvt.trainer_fit(missing, dataset), n)

    def other(train_dataset, seed):
        raise ModuleNotFoundError("No module named 'mine'", name="mine")

    with pytest.raises(ModuleNotFoundError, match="mine"):
        cvt.cross_val_ci(cvt.trainer_fit(other, dataset), n)
    with pytest.raises(TypeError, match="must return a Trainer"):
        cvt.cross_val_ci(cvt.trainer_fit(lambda rows, seed: None, dataset), n)
    everything = cvt.trainer_fit(lambda rows, seed: FakeTrainer(dataset, 0, True), dataset)
    with pytest.raises(ValueError, match="held-out rows included"):
        cvt.cross_val_ci(everything, n)
    three_axes = cvt.trainer_fit(lambda rows, seed: FakeTrainer(rows, seed, True), dataset,
                                 loss=lambda predictions, labels: predictions[:, :, None])
    with pytest.raises(ValueError, match="one loss per row"):
        cvt.cross_val_ci(three_axes, n)


@pytest.mark.parametrize(
    "predictions, labels",
    [
        (np.zeros((4, 3, 7)), np.zeros((4, 3), dtype=int)),  # tokens
        (np.zeros((4, 1)), np.zeros(4, dtype=int)),
        (np.zeros((4, 2)), None),
        (np.zeros((4, 2)), np.zeros((4, 2))),
    ],
)
def test_unusual_predictions_need_a_loss(predictions, labels):
    from cvtrace.torch.huggingface import _usual_loss

    with pytest.raises(ValueError, match="pass loss="):
        _usual_loss(predictions, labels)


@pytest.mark.parametrize("kind", ["plain", "blank", "stop", "group", "lora"])
def test_the_real_trainer(kind, tmp_path):
    transformers = pytest.importorskip("transformers")
    pytest.importorskip("accelerate")
    rng = np.random.default_rng(0)
    tokens, size = rng.integers(3, 50, (n, 12)), rng.integers(4, 13, n)
    mask = (np.arange(12) < size[:, None]).astype(int)
    rows = [{"input_ids": torch.tensor(t * m), "attention_mask": torch.tensor(m),
             "labels": int(t[0] % 2)} for t, m in zip(tokens, mask, strict=True)]
    names = transformers.TrainingArguments.__dataclass_fields__

    def make_trainer(train_dataset, seed):
        model = transformers.BertForSequenceClassification(transformers.BertConfig(
            vocab_size=50, hidden_size=16, num_hidden_layers=1, num_attention_heads=2,
            intermediate_size=16, max_position_embeddings=12, num_labels=2))
        options = {"num_train_epochs": 2, "per_device_train_batch_size": 8, "learning_rate": 1e-3,
                   "report_to": [], "save_strategy": "no", "use_cpu": True, "bf16": True,
                   "seed": seed, "disable_tqdm": True}
        more = {}
        if kind == "group":
            options |= ({"group_by_length": True} if "group_by_length" in names
                        else {"train_sampling_strategy": "group_by_length"})
        if kind == "lora":
            peft = pytest.importorskip("peft")
            model = peft.get_peft_model(model, peft.LoraConfig(
                task_type="SEQ_CLS", r=2, target_modules=["query", "value"]))
        if kind == "stop":
            train_dataset, more["eval_dataset"] = torch.utils.data.random_split(
                train_dataset, [0.8, 0.2], generator=torch.Generator().manual_seed(seed))
            more["callbacks"] = [transformers.EarlyStoppingCallback(1)]
            when = "eval_strategy" if "eval_strategy" in names else "evaluation_strategy"
            options |= {when: "epoch", "save_strategy": "epoch", "load_best_model_at_end": True}
        args = transformers.TrainingArguments(str(tmp_path / str(seed)), **options)
        return transformers.Trainer(model, args, train_dataset=train_dataset, **more)

    blank = (lambda item: {**item, "labels": -100}) if kind == "blank" else None
    fit = cvt.trainer_fit(make_trainer, rows, blank=blank)
    assert cvt.refit_noise(fit, n).change == 0
    result = cvt.cross_val_ci(fit, n)
    assert result.extra_fits == 2 and 0.3 < result.score < 1.2 and result.half > 0
