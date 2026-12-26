"""``audit`` and the command line: columns, scores, and the way back to ``cross_val_ci``."""

import csv
import json
import os
import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest
from sklearn.base import clone
from sklearn.datasets import make_classification, make_regression
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.model_selection import KFold, StratifiedKFold
from sklearn.tree import DecisionTreeClassifier, DecisionTreeRegressor

import cvtrace as cv
from cvtrace._audit import _column, lean_factor
from cvtrace.cli import main


@pytest.fixture(scope="module")
def binary():
    return make_classification(153, 8, n_informative=3, flip_y=0.1, random_state=0)


def held_out(model, X, y, splitter, method="predict", groups=None):
    """Folds and held-out predictions of an ordinary run."""
    fold, output = np.zeros(len(y), dtype=int), [None] * len(y)
    for k, (train, test) in enumerate(splitter.split(X, y, groups)):
        fold[test] = k
        for i, value in zip(test, getattr(clone(model).fit(X[train], y[train]), method)(X[test]),
                            strict=True):
            output[i] = value
    return fold, np.array(output)


def follow(report, model, X, y, table, method="predict", column="y_pred", **options):
    """Train what the report asks for until nothing is left."""
    extra = []
    while report.next_fit is not None:
        fit = report.next_fit
        assert np.array_equal(np.sort(np.r_[fit.train, fit.predict]), np.arange(len(y)))
        assert set(fit.left_out) <= set(fit.predict) and len(fit.left_out)
        new = getattr(clone(model).fit(X[fit.train], y[fit.train]), method)(X[fit.predict])
        extra.append({"row": fit.predict, column: new})
        report = cv.audit(table, extra=extra, **options)
    return report


@pytest.mark.parametrize("many", [1, 2, 4])
def test_audit_leads_to_the_interval_of_cross_val_ci(many):
    X, y = make_regression(100, 5, noise=20.0, random_state=1)
    model = DecisionTreeRegressor(max_depth=3, random_state=0)
    fold, output = held_out(model, X, y, KFold(5, shuffle=True, random_state=0))
    table = {"fold": fold, "y": y, "prediction": output}
    options = dict(metric="mean_absolute_error", extra_fits=many, random_state=3)
    first = cv.audit(table, **options)
    assert first.method == "worst_case" and first.next_fit.number == 1
    last = follow(first, model, X, y, table, column="prediction", **options)
    direct = cv.cross_val_ci(model, X, y, cv=fold, scoring="mean_absolute_error", extra_fits=many,
                             random_state=3)
    assert last.next_fit is None and last.extra_fits == direct.extra_fits
    assert last.interval == pytest.approx(direct.interval)
    assert last.usual_interval == pytest.approx(direct.usual_interval)
    assert last.widening == pytest.approx(direct.widening)


def test_one_planned_model_is_enough(tmp_path, capsys):
    X, y = make_regression(103, 5, noise=20.0, random_state=1)  # three rows beyond equal folds
    model = Ridge()
    fold, output = held_out(model, X, y, KFold(5, shuffle=True, random_state=0))
    file = write(tmp_path / "old.csv", {"fold": fold, "y": y, "y_pred": output})
    options = ["--metric", "mean_absolute_error"]
    assert main(["audit", file, *options]) == 0
    assert "--extra-fits 1 plans one model" in capsys.readouterr().out
    options += ["--extra-fits", "1"]
    plan = str(tmp_path / "next.csv")
    assert main(["audit", file, *options, "--plan", plan]) == 0
    assert "train one more model" in capsys.readouterr().out
    use = np.loadtxt(plan, delimiter=",", skiprows=1, dtype=str)[:, 1]
    train, predict = np.flatnonzero(use == "train"), np.flatnonzero(use == "predict")
    new = Ridge().fit(X[train], y[train]).predict(X[predict])
    extra = write(tmp_path / "extra.csv", {"row": predict, "y_pred": new})
    assert main(["audit", file, *options, "--extra", extra, "--json"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["method"] == "new_fold" and report["extra_fits"] == 1
    assert report["next_fit"] is None and 1 < report["widening"] < report["worst_factor"]
    assert main(["audit", file, *options, "--extra", extra]) == 0
    assert "with 1 extra fit: up to about" in capsys.readouterr().out
    assert main(["audit", file, *options, "--extra", extra, extra]) == 2
    assert "one extra model" in capsys.readouterr().err


def repeated_file(model, X, y, rounds=4, shuffle=True):
    """One line per row and round, in any order. The fold numbers go on from round to round."""
    parts = []
    for r in range(rounds):
        fold, output = held_out(model, X, y, KFold(5, shuffle=True, random_state=r))
        parts.append((np.full(len(y), r), np.arange(len(y)), fold + 5 * r, y, output))
    names = ("repeat", "id", "fold", "y", "y_pred")
    lines = dict(zip(names, map(np.concatenate, zip(*parts, strict=True)), strict=True))
    order = np.random.default_rng(0).permutation(rounds * len(y)) if shuffle else slice(None)
    return {name: values[order] for name, values in lines.items()}


def test_repeated_cross_validation_needs_no_other_model(tmp_path, capsys):
    X, y = make_regression(100, 5, noise=20.0, random_state=1)
    model = Ridge()
    table = repeated_file(model, X, y)
    report = cv.audit(table, metric="mean_absolute_error")
    pairs = [pair for r in range(4) for pair in KFold(5, shuffle=True, random_state=r).split(X)]
    direct = cv.cross_val_ci(model, X, y, cv=pairs, scoring="mean_absolute_error")
    assert (report.method, report.rounds, report.n_rows) == ("repeats", 4, 100)
    assert report.score == pytest.approx(direct.score) and report.next_fit is None
    assert report.interval == pytest.approx(direct.interval)
    assert report.usual_interval == pytest.approx(direct.usual_interval)
    file = write(tmp_path / "all.csv", table)
    assert main(["audit", file, "--metric", "mean_absolute_error"]) == 0
    text = capsys.readouterr().out
    assert "100 rows in 5 folds of 20, 4 rounds" in text and "from the rounds: up to" in text

    right = (y > 0).astype(int)
    perfect = cv.audit(table | {"y": right[table["id"]], "y_pred": right[table["id"]]})
    assert perfect.method == "certificate" and perfect.score == 1 > perfect.low
    alone = cv.audit(table | {"group": table["id"]}, metric="mean_absolute_error")
    assert alone.interval == pytest.approx(report.interval)  # every row is its own group


def test_as_many_rounds_as_folds_are_measured():
    X, y = make_regression(100, 5, noise=20.0, random_state=1)
    report = cv.audit(repeated_file(Ridge(), X, y, rounds=5), metric="mean_absolute_error")
    assert report.method == "repeats" and report.noise_sd > 0
    assert "measured" in str(report) and "up to about" not in str(report)
    assert "5 rounds of 5 folds are enough" in report.notes[-1]


@pytest.mark.parametrize("change, options, words", [
    ({"id": None}, {}, "add a column 'id'"),
    ({"id": 0}, {}, "every 'id' once"),
    ({"y": 0}, {}, "disagree on the true value"),
    ({}, {"extra": [{"row": [0], "y_pred": [1.0]}]}, "no extra models"),
])
def test_rounds_that_cannot_be_compared(change, options, words):
    X, y = make_regression(40, 3, noise=20.0, random_state=1)
    table = repeated_file(Ridge(), X, y, rounds=2, shuffle=False)
    for name, value in change.items():
        if value is None:
            del table[name]
        else:
            table[name] = np.r_[table[name][:-1], value]
    with pytest.raises(ValueError, match=words):
        cv.audit(table, **options)


def test_rows_beyond_equal_folds_count_in_the_score_and_never_in_training(binary):
    X, y = binary  # 153 rows, folds of 31 and 30
    model = DecisionTreeClassifier(max_depth=3, random_state=0)
    fold, output = held_out(model, X, y, StratifiedKFold(5, shuffle=True, random_state=0))
    report = cv.audit({"fold": fold, "truth": y, "pred": output})
    assert report.metric == "accuracy" and report.score == pytest.approx(np.mean(output == y))
    fit = report.next_fit
    away = np.flatnonzero(fold == int(fit.fold))
    assert set(away) <= set(fit.predict)
    assert set(fit.left_out) == set(fit.predict) - set(away)
    assert len(set(fold[fit.left_out])) == 1
    assert follow(report, model, X, y, {"fold": fold, "truth": y, "pred": output},
                  column="pred").method == "two_fits"


def test_probabilities_losses_and_labels(binary):
    X, y = binary
    model = LogisticRegression()
    fold, proba = held_out(model, X, y, StratifiedKFold(5), "predict_proba")
    names = np.array(["no", "yes"])[y]
    one = cv.audit({"fold": fold, "label": names, "p_no": proba[:, 0], "p_yes": proba[:, 1]})
    two = cv.audit({"fold": fold, "label": names, "prob": proba[:, 1]})
    three = cv.audit({"fold": fold, "label": y, "y_pred": proba[:, 1]})
    loss = -np.log(proba[np.arange(153), y])
    four = cv.audit({"fold": fold, "loss": loss})
    for report in (one, two, three, four):
        assert report.score == pytest.approx(loss.mean())
        assert report.usual_interval == pytest.approx(one.usual_interval)
    assert one.metric == "log_loss" and not one.greater_is_better
    accuracy = cv.audit({"fold": fold, "label": names, "prob": proba[:, 1]}, metric="accuracy")
    correct = cv.audit({"fold": fold, "correct": (proba[:, 1] > 0.5) == y})
    assert accuracy.interval == pytest.approx(correct.interval) and correct.metric == "accuracy"
    brier = cv.audit({"fold": fold, "label": names, "prob": proba[:, 1]}, metric="brier_score")
    assert brier.score == pytest.approx(np.mean((proba[:, 1] - y) ** 2))


def test_more_than_twenty_text_classes_are_labels():
    rng = np.random.default_rng(0)
    truth = np.array([f"c{i:02d}" for i in np.arange(400) % 50])
    guess = np.where(rng.random(400) < 0.7, truth, "c00")
    for kind in (str, object):
        report = cv.audit({"fold": np.arange(400) // 50 % 4, "y_true": truth.astype(kind),
                           "y_pred": guess.astype(kind)})
        assert report.metric == "accuracy"
        assert report.score == pytest.approx(np.mean(truth == guess))
    numbers = np.arange(400) % 50
    for kind in (int, object):
        report = cv.audit({"fold": np.arange(400) // 50 % 4, "y_true": numbers.astype(kind),
                           "y_pred": (numbers + rng.normal(size=400)).astype(kind)})
        assert report.metric == "r2"


@pytest.mark.parametrize("positive, many", [("a", 2), ("b", 2), ("a", 3), ("b", 3), ("c", 3)])
def test_positive_picks_its_own_column_of_probabilities(positive, many):
    rng = np.random.default_rng(0)
    code = rng.integers(0, many, 200)
    proba = 0.1 * rng.random((200, many)) + 0.8 * np.eye(many)[code]
    proba /= proba.sum(axis=1, keepdims=True)
    names = "abc"[:many]
    table = {"fold": np.arange(200) % 5, "y_true": np.array(list(names))[code]}
    k = names.index(positive)
    one = cv.audit(table | {"proba": proba[:, k]}, positive=positive)
    table |= {f"p_{name}": proba[:, i] for i, name in enumerate(names)}
    listed = ",".join(f"p_{name}" for name in names)
    for options in ({"proba": listed}, {}):
        report = cv.audit(table, positive=positive, **options)
        assert report.interval == pytest.approx(one.interval) and not report.warnings
        assert report.columns["probability"] == f"p_{positive}"
    assert cv.audit(table, positive=positive, proba=listed, metric="roc_auc").score > 0.9
    guess = np.where(rng.random(200) < 0.8, table["y_true"], "a")
    report = cv.audit(table | {"y_pred": guess}, positive=positive, metric="f1")
    assert report.columns["prediction"] == "y_pred"


def test_positive_with_labels_and_probabilities():
    i = np.arange(200)
    y = np.where(i % 2, "a", "b")
    p = np.where(i % 2, 0.9, 0.1)
    table = dict(fold=i % 5, y_true=y, y_pred=y[::-1], p_a=p, p_b=1 - p)
    result = cv.audit(table, positive="a", metric="log_loss")
    assert result.score == pytest.approx(-np.log(0.9))
    assert cv.audit(table, positive="a", metric="roc_auc").score == pytest.approx(1)
    assert cv.audit(table, positive="a", metric="f1").score == pytest.approx(0)
    assert cv.audit(table, positive="a").score == pytest.approx(0)


def test_repeated_row_in_the_extra_table_is_refused():
    i = np.arange(200)
    table = dict(fold=i % 5, loss=i % 7)
    rows = cv.audit(table, extra_fits=1).next_fit.predict
    extra = dict(row=np.r_[rows, rows[0]], loss=np.r_[rows % 7, 25])
    with pytest.raises(ValueError, match="more than one"):
        cv.audit(table, extra_fits=1, extra=extra)


@pytest.mark.parametrize("value", [-1, 0.3, 2])
def test_accuracy_needs_binary_hits(value):
    with pytest.raises(ValueError, match="1 for right"):
        cv.audit(dict(fold=np.arange(100) % 5, correct=np.full(100, value)))


def test_extra_predictions_on_incompatible_folds_are_refused():
    table = dict(fold=np.repeat(np.arange(3), [20, 40, 90]), loss=np.arange(150) % 7)
    with pytest.raises(ValueError, match="differ too much"):
        cv.audit(table, extra=dict(row=np.arange(150), loss=np.arange(150) % 7))


def test_differences_of_losses_have_no_assumed_range():
    change = np.zeros(1000)
    change[:3] = 1
    fold = np.arange(1000) % 5
    one, two = (cv.audit({"fold": fold, "change": sign * change}, loss="change")
                for sign in (1, -1))
    assert one.method == two.method == "worst_case"
    assert one.interval == pytest.approx((-two.high, -two.low))
    assert one.low < 0 < one.high
    declared = cv.audit({"fold": fold, "wrong": change == 1}, loss="wrong")
    assert declared.method == "certificate" and declared.low >= 0
    equal = cv.audit({"fold": fold, "change": 0 * change}, loss="change")
    assert equal.interval == (-np.inf, np.inf)


def test_groups_are_the_units():
    rng = np.random.default_rng(0)
    patient = np.repeat(np.arange(60), 3)
    fold, truth = np.arange(60)[patient] % 5, rng.integers(0, 2, 60)[patient]
    guess = np.where(rng.random(60)[patient] < 0.8, truth, 1 - truth)
    table = {"fold": fold, "y_true": truth, "y_pred": guess}
    rows, groups = cv.audit(table), cv.audit(table | {"patient": patient})
    assert groups.n_groups == 60 and rows.n_groups is None
    ratio = (groups.usual_high - groups.usual_low) / (rows.usual_high - rows.usual_low)
    assert ratio == pytest.approx(np.sqrt(3), rel=0.05)  # all rows of a patient are alike
    assert set(patient[groups.next_fit.left_out]) and np.all(
        np.bincount(patient[groups.next_fit.left_out])[np.unique(
            patient[groups.next_fit.left_out])] == 3)
    with pytest.raises(ValueError, match="split between folds"):
        cv.audit(table | {"patient": np.roll(patient, 1), "fold": np.arange(180) % 5})


def test_factor_of_small_least_squares_models():
    from sklearn.linear_model import LinearRegression

    ratio = []
    for seed in range(40):
        rng = np.random.default_rng(seed)
        X, y = rng.normal(size=(250, 20)), rng.normal(size=250)
        ratio.append(cv.cross_val_ci(LinearRegression(fit_intercept=False), X, y, random_state=seed,
                                     scoring="mean_squared_error").ratio)
    assert np.sqrt(1 + np.mean(ratio)) == pytest.approx(lean_factor(20 / 200, 5), abs=0.01)


def test_unequal_folds_and_perfect_predictions():
    rng = np.random.default_rng(0)
    truth = rng.normal(size=100)
    fold = np.repeat([0, 1, 2], [20, 30, 50])
    report = cv.audit({"fold": fold, "truth": truth, "pred": truth + rng.normal(size=100)})
    assert report.metric == "r2" and report.next_fit is None
    assert "differ much in size" in str(report)
    labels = np.arange(100) % 2
    perfect = cv.audit({"fold": np.arange(100) % 5, "truth": labels, "pred": labels})
    assert perfect.score == perfect.high == 1 and 0.7 < perfect.low < 1
    assert perfect.method == "certificate" and perfect.next_fit is None and "bound" in str(perfect)
    exact = cv.audit({"fold": np.arange(100) % 5, "truth": truth, "pred": truth},
                     metric="mean_absolute_error")
    assert exact.high == np.inf and "no interval can be given" in str(exact)
    assert json.dumps(exact.to_dict(), allow_nan=False)


@pytest.mark.parametrize("table, options, words", [
    ({"y": [1, 0], "pred": [1, 0]}, {}, "fold of every row"),
    ({"fold": [0, 1, 0, 1], "y": [1, 0, 1, 0]}, {}, "one with predictions"),
    ({"fold": [0, 1, 0, 1], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {"pred": "output"},
     "no column 'output'"),
    ({"fold": [0, 1, 1, 1], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {}, "two folds or more"),
    ({"fold": [0, 1, 0, 1], "y": ["a", "b", "a", "b"], "pred": [1, 0, 1, 1]}, {}, "do not match"),
    ({"fold": [0, 1], "y": [1]}, {}, "one length"),
    ({"fold": [0, 1, 0, 1], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {"metric": "log_loss"},
     "probabilities"),
    ({"fold": [0, 1, 0, 1], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {"extra_fits": 3}, "even"),
    ({"fold": [0, 1, np.nan, 1], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {},
     "'fold' is empty in 1 of 4 rows, first in row 2"),
    ({"fold": [0, 1, 0, 1], "y": ["a", "b", "a", "b"], "pred": ["a", "", "b", ""]}, {},
     "'pred' is empty in 2 of 4 rows, first in row 1"),
    ({"fold": [0, 1, 0, 1], "y": [1, 0, 1, 0], "p": [0.1, np.nan, 0.3, 0.2]}, {}, "'p' is empty"),
    ({"split": ["train", "train", "test", "test"], "y": [1, 0, 1, 0], "pred": [1, 0, 1, 1]}, {},
     "no fold numbers"),
    ({"repeat": [0, 0, 0, 0, 1, 1, 1, 1], "fold": [0, 1] * 4, "y": [1, 0, 1, 0] * 2,
      "pred": [1, 0, 1, 1] * 2}, {}, "repeated cross-validation"),
    ({"fold": [0, 1, 0, 1], "loss": [1, 0, 0, 1]}, {"metric": "accuracy"}, "accuracy does not fit"),
    ({"fold": [0, 1, 0, 1], "loss": [1, 0, 0, 1]}, {"metric": "neg_log_loss"}, "does not fit"),
    ({"fold": [0, 1, 0, 1], "loss": [1, 0, 0, 1]}, {"metric": "root_mean_squared_error"},
     "does not fit"),
    ({"fold": [0, 1, 0, 1], "loss": [1, 0, 0, 1]}, {"metric": "nonsense"}, "does not fit"),
    ({"fold": [0, 1, 0, 1], "correct": [1, 0, 0, 1]}, {"metric": "log_loss"}, "does not fit"),
    ({"fold": [0, 1, 0, 1], "y": [0.3, 1.2, 2.5, 0.1], "pred": [1.3, 0.2, 1.5, 1.1]},
     {"metric": "accuracy"}, "accuracy needs predicted labels"),
])
def test_messages_name_the_problem(table, options, words):
    with pytest.raises(ValueError, match=words):
        cv.audit(table, **options)


def test_rows_that_share_an_id_are_pointed_out(binary):
    _, y = binary
    row = np.arange(len(y))
    guess = np.where(row % 3 == 0, 1 - y, y)
    table = {"id": row // 2, "fold": row // 2 % 5, "y": y, "pred": guess}
    assert "same 'id'" in str(cv.audit(table))
    assert "same 'id'" not in str(cv.audit(table, group="id"))
    assert "same 'id'" not in str(cv.audit(table | {"id": row}))


# ------------------------------------------------------------------------------------- command line
def write(path, table):
    with open(path, "w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file)
        writer.writerow(table)
        writer.writerows(zip(*table.values(), strict=True))
    return str(path)


def test_command_line_from_the_first_report_to_the_measured_interval(tmp_path, capsys, binary):
    X, y = binary
    model = DecisionTreeClassifier(max_depth=3, random_state=0)
    fold, output = held_out(model, X, y, StratifiedKFold(5, shuffle=True, random_state=0))
    data = write(tmp_path / "old.csv", {"id": np.arange(153) + 1000, "Fold": fold, "Y_true": y,
                                        "Y_pred": output})
    plan, files = str(tmp_path / "next.csv"), []
    assert main(["audit", data, "--plan", plan]) == 0
    text = capsys.readouterr().out
    assert "long enough for all" in text and "train 2 more models" in text and plan in text
    for number in range(2):
        with open(plan, newline="", encoding="utf-8") as file:
            use = np.array([line["use"] for line in csv.DictReader(file)])
        train, predict = np.flatnonzero(use == "train"), np.flatnonzero(use == "predict")
        new = clone(model).fit(X[train], y[train]).predict(X[predict])
        files.append(write(tmp_path / f"extra{number}.csv", {"row": predict, "Y_pred": new}))
        assert main(["audit", data, "--plan", plan, "--extra", *files]) == 0
    assert "with 2 extra fits" in capsys.readouterr().out
    assert main(["audit", data, "--extra", *files, "--json"]) == 0
    result = json.loads(capsys.readouterr().out)
    table = {"fold": fold, "y_true": y, "y_pred": output}
    direct = follow(cv.audit(table), model, X, y, table)
    assert (result["low"], result["high"]) == pytest.approx(direct.interval)
    assert result["next_fit"] is None and result["columns"]["fold"] == "Fold"


def test_csv_dialects(tmp_path):
    import gzip

    text = "fold;truth;pred\n0;1,5;2\n"
    good = "fold;truth;pred\n" + "".join(f"{i % 3};{i % 7}.5;{i % 5}\n" for i in range(30))
    (tmp_path / "a.csv").write_text(good, encoding="utf-8-sig")
    with gzip.open(tmp_path / "b.csv.gz", "wt", encoding="utf-8") as file:
        file.write(good.replace(";", ","))
    one, two = (cv.audit(tmp_path / name) for name in ("a.csv", "b.csv.gz"))
    assert one.interval == two.interval and one.metric == "r2" and one.n_rows == 30
    (tmp_path / "c.csv").write_text(text + "1;2\n", encoding="utf-8")
    with pytest.raises(ValueError, match="line 3 of .* has 2 entries"):
        cv.audit(tmp_path / "c.csv")


def test_decimal_commas(tmp_path):
    rng = np.random.default_rng(1)
    truth, pred = rng.integers(2, 9, 40) / 2, rng.normal(3, 1, 40)  # grades, few distinct values
    lines = [f"{i % 4};{t};{o}" for i, (t, o) in enumerate(zip(truth, pred, strict=True))]
    for name, comma in (("point.csv", False), ("comma.csv", True)):
        text = "\n".join(["fold;truth;pred", *lines])
        (tmp_path / name).write_text(text.replace(".", ",") if comma else text, encoding="utf-8")
    one, two = (cv.audit(tmp_path / name) for name in ("point.csv", "comma.csv"))
    assert one.metric == two.metric == "r2" and one.interval == two.interval
    assert _column(["0,562", "1,234", ""], True)[:2].tolist() == [0.562, 1.234]
    assert _column(["-2,5e-3", "7"], True).tolist() == [-0.0025, 7.0]
    for text in (["1,234", "987"], ["1.234,5", "2,5"], ["a,b", "0,5"], ["Ulm", "Bonn"]):
        assert _column(text, True).tolist() == text  # thousands, or no numbers
    assert _column(["0,5", "0,7"]).tolist() == ["0,5", "0,7"]


@pytest.mark.parametrize("name", ["fold", "y_true", "y_pred", "correct"])
@pytest.mark.parametrize("numbers", [True, False])
@pytest.mark.parametrize("gap", ["NA", "NaN", "null"])
def test_gaps_in_a_file_are_named(tmp_path, capsys, name, numbers, gap):
    labels = ["0", "1"] if numbers else ["False", "True"]
    table = {"fold": [str(i // 2 % 5) for i in range(40)], "y_true": labels * 20,
             "y_pred": labels * 20}
    if name == "correct":
        table = {"fold": table["fold"], "correct": labels * 20}
    table[name][7] = gap
    path = write(tmp_path / "gap.csv", table)
    for options in ([], ["--positive", labels[1]] if name == "y_true" else []):
        assert main(["audit", path, *options]) == 2
        assert f"{name!r} is empty in 1 of 40 rows, first in row 7" in capsys.readouterr().err


@pytest.mark.parametrize("words", [("True", "False"), ("TRUE", "FALSE"), ("true", "false")])
def test_hits_written_as_words(tmp_path, words):
    hit = np.arange(100) % 7 > 0
    fold = np.arange(100) % 5
    path = write(tmp_path / "hits.csv", {"fold": fold, "correct": np.where(hit, *words)})
    assert cv.audit(path).interval == cv.audit({"fold": fold, "correct": hit}).interval
    lost = write(tmp_path / "lost.csv", {"fold": fold, "wrong": np.where(hit, *words[::-1])})
    assert cv.audit(lost, loss="wrong").score == pytest.approx(np.mean(~hit))
    text = write(tmp_path / "labels.csv", {"fold": fold, "y_true": np.where(hit, *words),
                                          "y_pred": np.where(hit, *words)})
    assert cv.audit(text, positive=words[0]).score == 1


def test_files_that_are_not_text_in_utf8(tmp_path, capsys):
    for name, content in (("latin.csv", "fold;truth;pred\n0;f\xfcr;f\xfcr\n".encode("cp1252")),
                          ("sheet.xlsx", b"PK\x03\x04\x14\x00\x08\x08\x08\x00\xe2\x9c\xf6")):
        (tmp_path / name).write_bytes(content)
        assert main(["audit", str(tmp_path / name)]) == 2
        assert f"{name} is not a CSV file in UTF-8" in capsys.readouterr().err


def test_data_frames(binary):
    pd = pytest.importorskip("pandas")
    rng = np.random.default_rng(0)
    table = {"fold": np.arange(60) % 5, "target": rng.integers(0, 2, 60),
             "yhat": rng.integers(0, 2, 60)}
    assert cv.audit(pd.DataFrame(table)).interval == cv.audit(table).interval


def test_missing_predictions_are_named(binary):
    X, y = binary
    model = DecisionTreeClassifier(max_depth=3, random_state=0)
    fold, output = held_out(model, X, y, StratifiedKFold(5))
    table = {"fold": fold, "y": y, "pred": output}
    fit = cv.audit(table).next_fit
    new = clone(model).fit(X[fit.train], y[fit.train]).predict(X[fit.predict])
    with pytest.raises(ValueError, match="extra model 1: no prediction for the rows"):
        cv.audit(table, extra={"row": fit.predict[3:], "pred": new[3:]})
    with pytest.raises(ValueError, match="needs a column 'row'"):
        cv.audit(table, extra={"pred": new[3:]})
    with pytest.raises(ValueError, match="no column 'pred'"):
        cv.audit(table, extra={"row": fit.predict, "guess": new})
    in_order = cv.audit(table, extra={"pred": new})
    with_rows = cv.audit(table, extra={"row": fit.predict[::-1], "pred": new[::-1]})
    np.testing.assert_array_equal(in_order.next_fit.left_out, with_rows.next_fit.left_out)


def test_command_line_errors_are_one_line(tmp_path, capsys):
    assert main(["audit", str(tmp_path / "none.csv")]) == 2
    assert capsys.readouterr().err.startswith("cvtrace: ")
    path = write(tmp_path / "x.csv", {"a": [1, 2], "b": [3, 4]})
    assert main(["audit", path]) == 2
    assert "fold of every row" in capsys.readouterr().err


def test_module_runs_as_a_program():
    source = str(Path(cv.__file__).resolve().parents[1])
    run = subprocess.run([sys.executable, "-m", "cvtrace", "--version"], capture_output=True,
                         text=True, check=True, env={**os.environ, "PYTHONPATH": source})
    assert run.stdout.strip() == f"cvtrace {cv.__version__}"


# --------------------------------------------------------------------------------------- self-check
def test_selfcheck_runs_and_passes(capsys):
    result = cv.selfcheck(seconds=600, runs=60)
    assert result.ok and result.runs == 60 and result.corrected > result.usual
    text = capsys.readouterr().out
    assert "works on this machine" in text and json.dumps(result.to_dict())
    assert main(["selfcheck", "--seconds", "0.1", "--json"]) in (0, 1)
    assert json.loads(capsys.readouterr().out)["runs"] == 20
