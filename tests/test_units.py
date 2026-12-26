import numpy as np
import pytest

from cvtrace.echo import echo_bar
from cvtrace.units import block_units, group_units, row_weights, unit_fit, unit_losses


def ridge(X, y, calls=None):
    def fit(w):
        if calls is not None:
            calls.append(w.copy())
        A = X * w[:, None]
        return (y - X @ np.linalg.solve(A.T @ X + np.eye(X.shape[1]), A.T @ y)) ** 2

    return fit


def test_blocks_leave_gaps_and_the_incomplete_end_unused():
    assert block_units(11, 3, 1).tolist() == [0, 0, 0, -1, 1, 1, 1, -1, 2, 2, 2]
    assert block_units(8, 3).tolist() == [0, 0, 0, 1, 1, 1, -1, -1]
    with pytest.raises(ValueError):
        block_units(2, 3)


def test_groups_follow_the_first_appearance():
    assert group_units(["b", "a", "b", "c", "a"]).tolist() == [0, 1, 0, 2, 1]


def test_unit_losses_keep_the_row_average():
    unit = np.array([0, 0, 0, 1, -1, 2, 2])
    loss = np.array([1.0, 2.0, 3.0, 10.0, 99.0, 4.0, 6.0])
    for center in (0.0, 5.0):
        assert np.isclose(unit_losses(loss, unit, center).mean(), loss[unit >= 0].mean())
    equal = np.repeat(np.arange(3), 2)
    assert np.allclose(unit_losses(loss[:6], equal, 7.0), loss[:6].reshape(3, 2).mean(1))


def test_row_weights_remove_whole_units_and_the_rows_near_the_test_fold():
    unit, fold = block_units(12, 3), np.array([0, 1, 0, 1])
    assert row_weights([1, 0, 1, 0], unit).tolist() == [1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0]
    near = row_weights([1, 0, 1, 0], unit, fold, gap=1)
    assert near.tolist() == [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
    # a training unit that was left out on purpose does not count as held out
    wide = row_weights([0, 0, 1, 0], unit, fold, gap=1)
    assert wide.tolist() == [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]


def test_units_of_one_row_change_nothing():
    rng = np.random.default_rng(0)
    X, y, fold = rng.standard_normal((60, 5)), rng.standard_normal(60), np.arange(60) % 5
    rows = echo_bar(ridge(X, y), fold, rounds=2, seed=3)
    units = echo_bar(unit_fit(ridge(X, y), np.arange(60), fold), fold, rounds=2, seed=3)
    for key in ("estimate", "half", "conventional_half", "ratio"):
        assert np.isclose(rows[key], units[key])


def test_groups_give_the_row_average_and_two_extra_models():
    rng = np.random.default_rng(1)
    unit = group_units(np.repeat(np.arange(50), rng.integers(1, 6, 50)))
    X, y, fold, calls = (
        rng.standard_normal((len(unit), 4)),
        rng.standard_normal(len(unit)),
        np.arange(50) % 5,
        [],
    )
    out = echo_bar(unit_fit(ridge(X, y, calls), unit, fold), fold, rounds=1)
    loss = np.zeros(len(unit))
    for k in range(5):
        test = fold[unit] == k
        loss[test] = ridge(X, y)((~test).astype(float))[test]
    assert np.isclose(out["estimate"], loss.mean())
    assert len(calls) == 5 + 2 == out["models"]
    assert all(
        len(np.unique(w[unit == c])) == 1 for w in calls for c in range(50)
    )  # units stay whole


def test_the_group_bar_has_the_right_size_when_sizes_vary():
    rng, half, error = np.random.default_rng(2), [], []
    for _ in range(400):
        size = rng.integers(1, 9, 100)
        unit = np.repeat(np.arange(100), size)
        loss = 1 + size[unit] / 8 + rng.standard_normal(100)[unit]  # larger groups are harder
        fold = np.arange(100) % 5
        fit = unit_fit(lambda w, loss=loss: loss, unit, fold)
        out = echo_bar(fit, fold)
        half.append(out["conventional_half"] / 1.96)
        error.append(out["estimate"] - (1 + np.mean(np.arange(1, 9) ** 2) / 4.5 / 8))
    assert abs(np.sqrt(np.mean(np.square(half))) / np.std(error) - 1) < 0.1
    assert abs(np.mean(error)) < 0.03


def test_time_blocks_keep_the_row_mean_with_both_kinds_of_gap():
    import cvtrace as cv

    unit = cv.block_units(83, 6, gap=2)
    fold = np.arange(10) % 2
    y = np.arange(len(unit), dtype=float)
    calls = []
    buffer = np.empty_like(y)

    def fit_rows(w):
        calls.append(w.copy())
        buffer[:] = (y - np.average(y, weights=w)) ** 2
        return buffer

    fit = cv.unit_fit(fit_rows, unit, fold, gap=3)
    result = cv.echo_bar(fit, fold, seed=3)
    expected = []
    for k in range(2):
        test = np.flatnonzero((unit >= 0) & (fold[unit] == k))
        distance = np.abs(np.arange(len(unit))[:, None] - test).min(axis=1)
        train = (unit >= 0) & (distance > 3)
        np.testing.assert_array_equal(calls[k], train)
        expected.extend((y[test] - y[train].mean()) ** 2)
    assert result["estimate"] == pytest.approx(np.mean(expected))
    assert len(calls) == result["models"]
    assert all(not w[unit < 0].any() for w in calls)


@pytest.mark.parametrize(
    "unit, fold",
    [
        ([-1, -1], []),
        ([0, 2, 3], [0, 0, 1, 1]),
        ([0, 1, 2, 3], [0, 1]),
        ([0, 1, 2, 3], [0, 0, 0, 1]),
        ([0, 1, 2, 3], [0, 0, -1, -1]),
    ],
)
def test_bad_partition_is_rejected_before_training(unit, fold):
    with pytest.raises(ValueError):
        unit_fit(lambda w: pytest.fail("unexpected training"), unit, fold)


def test_invalid_gaps_and_loss_shapes():
    unit, fold = np.arange(4), np.array([0, 0, 1, 1])
    with pytest.raises(ValueError):
        row_weights([1, 1, 0, 0], unit, gap=1)
    with pytest.raises(ValueError):
        block_units(7, 2, gap=0.5)
    with pytest.raises(ValueError):
        unit_fit(lambda w: w, unit, fold, gap=-1)
    with pytest.raises(ValueError):
        unit_fit(lambda w: w[:, None], unit, fold)
    with pytest.raises(ValueError):
        unit_fit(lambda w: np.full_like(w, np.nan), unit, fold)
