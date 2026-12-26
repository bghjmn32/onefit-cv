"""Input as other programs leave it: containers, types, gaps and extreme values.

Every case has to end in one of two ways: with the numbers of the plain NumPy arrays, or with a
``ValueError`` that says what is wrong.  An interval that is not a number is neither.
"""

import tracemalloc
import warnings
from functools import partial
from math import isfinite, sqrt

import numpy as np
import pytest
from scipy import sparse
from sklearn.base import BaseEstimator, ClassifierMixin
from sklearn.compose import ColumnTransformer
from sklearn.dummy import DummyClassifier
from sklearn.ensemble import RandomForestClassifier
from sklearn.feature_extraction.text import CountVectorizer
from sklearn.impute import SimpleImputer
from sklearn.linear_model import LogisticRegression, Ridge
from sklearn.naive_bayes import MultinomialNB
from sklearn.pipeline import make_pipeline
from sklearn.preprocessing import OneHotEncoder, StandardScaler
from sklearn.tree import DecisionTreeClassifier

from cvtrace import (
    audit,
    compare,
    cross_val_ci,
    echo_bar,
    onefit_bar,
    onefit_from_losses,
    planned_fold,
    swap_bar,
)
from cvtrace.cli import main
from cvtrace.models import Ridge as PackageRidge

N, K = 200, 5
RNG = np.random.default_rng(0)
X = RNG.integers(0, 6, size=(N, 5)).astype(float)  # whole numbers are exact in every type
Y = (X[:, 0] + X[:, 1] + RNG.integers(0, 5, N) > 6).astype(int)
Z = X @ [1.0, 0.5, 0, 0, 0] + RNG.normal(size=N)
FOLD = RNG.permutation(N) % K
ROWS = planned_fold(FOLD)
A, B = np.round(8 * RNG.exponential(size=(2, N))) / 8  # and so are these losses
LOSSES = (A, B, FOLD, A[ROWS] + 0.25 * (ROWS % 3), B[ROWS], ROWS)
TABLES = np.stack([A, B, A + B]), np.stack([RNG.permutation(N) % K for _ in range(3)])
TREE, BAYES = DecisionTreeClassifier(max_depth=3, random_state=0), MultinomialNB()

CALLS = {
    "onefit_bar": lambda X, y: onefit_bar(TREE, BAYES, X, y),
    "compare": lambda X, y: compare(TREE, BAYES, X, y),
    "compare, one more fit": lambda X, y: compare(TREE, BAYES, X, y, extra_fits=1),
    "cross_val_ci": lambda X, y: cross_val_ci(TREE, X, y),
    "cross_val_ci, AUC": lambda X, y: cross_val_ci(TREE, X, y, scoring="roc_auc"),
}
every_call = pytest.mark.parametrize("name", CALLS)
quiet = pytest.mark.filterwarnings("ignore::RuntimeWarning")


def numbers(result):
    """What a result says, without the remarks about the table."""
    if isinstance(result, dict):
        return result
    return {"interval": result.interval, "usual": result.usual_interval}


def assert_same(result, plain):
    np.testing.assert_equal(numbers(result), numbers(plain))


def number_or_words(call):
    """Finite ends of the interval, or None after a ValueError; everything else is a failure."""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        try:
            result = call()
        except ValueError as error:
            assert len(str(error)) > 10
            return None
    ends = (result["low"], result["high"]) if isinstance(result, dict) else result.interval
    assert isfinite(ends[0]) and isfinite(ends[1]) and ends[0] <= ends[1]
    return ends


@pytest.fixture(scope="module")
def plain():
    return {name: call(X, Y) for name, call in CALLS.items()}


@pytest.fixture(scope="module")
def pd():
    return pytest.importorskip("pandas")


@pytest.fixture(scope="module")
def index():
    """Names of the rows after a shuffle and a filter: out of order and with gaps."""
    return np.random.default_rng(1).permutation(3 * N)[:N]


# ------------------------------------------------------------------- features and labels of a user
FEATURES = {
    "list": lambda: X.tolist(), "tuple": lambda: tuple(map(tuple, X)),
    "float32": lambda: X.astype("float32"), "int64": lambda: X.astype("int64"),
    "uint8": lambda: X.astype("uint8"), "Fortran": lambda: np.asfortranarray(X),
    "strides": lambda: np.repeat(X, 2, axis=0)[::2],
}
LABELS = {
    "list": lambda: Y.tolist(), "column": lambda: Y[:, None], "float": lambda: Y.astype(float),
    "uint8": lambda: Y.astype("uint8"), "bool": lambda: Y > 0,
    "text": lambda: np.array(["no", "yes"])[Y],
    "object": lambda: np.array(["no", "yes"], dtype=object)[Y],
}


@every_call
@pytest.mark.parametrize("form", FEATURES)
def test_features_in_other_arrays(plain, name, form):
    assert_same(CALLS[name](FEATURES[form](), Y), plain[name])


@every_call
@pytest.mark.parametrize("form", LABELS)
def test_labels_in_other_arrays(plain, name, form):
    assert_same(CALLS[name](X, LABELS[form]()), plain[name])


@every_call
@pytest.mark.filterwarnings("ignore::scipy.sparse.SparseEfficiencyWarning")
@pytest.mark.parametrize("form", ["csr", "csc", "coo", "bsr", "dia", "lil", "dok", "hstack",
                                  "coo_array"])
def test_sparse_features_in_every_format(plain, name, form):
    """``scipy.sparse.hstack`` and others return a format whose rows cannot be selected."""
    if form == "hstack":
        table = sparse.hstack([sparse.csr_matrix(X[:, :2]), sparse.csr_matrix(X[:, 2:])])
    elif form == "coo_array":
        table = sparse.coo_array(X)
    else:
        table = sparse.csr_matrix(X).asformat(form)
    assert_same(CALLS[name](table, Y), plain[name])


def test_models_of_this_package_ask_for_a_dense_table():
    model = PackageRidge(1.0)
    for call in (lambda X: cross_val_ci(model, X, Z), lambda X: onefit_bar(model, model, X, Z)):
        with pytest.raises(ValueError, match=r"need a dense X; pass X.toarray\(\)"):
            call(sparse.csr_matrix(X))


@every_call
def test_booleans_are_the_numbers_0_and_1(name):
    assert_same(CALLS[name](X > 2, Y), CALLS[name]((X > 2).astype(float), Y))


@every_call
def test_a_data_frame_goes_by_position_and_not_by_its_index(plain, pd, index, name):
    frame, labels = pd.DataFrame(X, index=index), pd.Series(Y, index=index)
    others = pd.Series(Y, index=index[::-1])  # the same names in another order pair nothing anew
    for y in (labels, others, labels.to_frame(), labels.astype("category"), labels.astype("Int64")):
        assert_same(CALLS[name](frame, y), plain[name])
    assert_same(CALLS[name](frame.astype(pd.SparseDtype("float", 0.0)), Y), plain[name])


def test_texts_in_any_list(pd, index):
    words, rng = np.array(["good", "bad", "film", "plot", "dull"]), np.random.default_rng(4)
    texts = [" ".join(words[rng.integers(0, 5, 4 + y)]) for y in Y]
    pair = [make_pipeline(CountVectorizer(), model) for model in (LogisticRegression(), BAYES)]
    first = onefit_bar(*pair, texts, Y)
    assert first["half"] > 0
    for form in (np.array(texts), np.array(texts, dtype=object), pd.Series(texts, index=index)):
        assert_same(onefit_bar(*pair, form, Y), first)


@every_call
def test_files_that_can_only_be_read(plain, tmp_path, name):
    for file, values in {"X": X, "y": Y}.items():
        np.save(tmp_path / file, values)
    table, labels = (np.load(tmp_path / f"{file}.npy", mmap_mode="r") for file in "Xy")
    assert isinstance(table, np.memmap) and not table.flags.writeable
    assert_same(CALLS[name](table, labels), plain[name])


# ----------------------------------------------------------------------- learners with a memory
def mixed(model):
    """Categories, and numbers with gaps, each with a preparation of their own."""
    return make_pipeline(ColumnTransformer([
        ("kind", OneHotEncoder(handle_unknown="ignore"), ["kind"]),
        ("size", make_pipeline(SimpleImputer(), StandardScaler()), ["size", "age"])]), model)


def test_a_column_transformer_and_a_seed_that_was_left_open(pd, index):
    frame = pd.DataFrame({"kind": np.array(["a", "b", "c"])[(X[:, 0] % 3).astype(int)],
                          "size": np.where(X[:, 1] > 4, np.nan, X[:, 1]), "age": X[:, 2]})
    pair = mixed(RandomForestClassifier(10)), mixed(LogisticRegression())
    first = onefit_bar(*pair, frame, Y)
    assert first["half"] > 0
    assert_same(onefit_bar(*pair, frame.set_index(index), pd.Series(Y, index=index)), first)


class Untidy(ClassifierMixin, BaseEstimator):
    """Writes into the arrays that it gets, and refuses to be trained twice."""

    def __init__(self, tidy=False):
        self.tidy = tidy

    def fit(self, X, y):
        assert not hasattr(self, "cut_")
        self.classes_, self.cut_ = np.unique(y), X[:, 0].mean()
        if not self.tidy:
            X[:], y[:] = -1, 0
        return self

    def predict(self, X):
        found = (X[:, 0] > self.cut_).astype(int)
        if not self.tidy:
            X[:] = -1
        return found


def test_a_learner_that_writes_into_its_arrays_changes_nothing_for_the_others():
    table, labels = X.copy(), Y.copy()
    for call in (lambda m: onefit_bar(m, TREE, table, labels),
                 lambda m: compare(m, TREE, table, labels),
                 lambda m: cross_val_ci(m, table, labels, cv=3)):
        assert_same(call(Untidy()), call(Untidy(tidy=True)))
    assert np.array_equal(table, X) and np.array_equal(labels, Y)


# --------------------------------------------------------------------------- losses that you have
FORMS = {
    "list": lambda v: v.tolist(), "float32": lambda v: v.astype("float32"),
    "object": lambda v: v.astype(object), "Fortran": lambda v: np.asfortranarray(v),
    "strides": lambda v: np.repeat(v, 2, axis=-1)[..., ::2],
}


@pytest.mark.parametrize("form", FORMS)
def test_losses_in_other_arrays(form):
    a, b, fold, new_a, new_b, rows = LOSSES
    new = [FORMS[form](v) for v in (a, b, new_a, new_b)]
    assert_same(onefit_from_losses(*new[:2], fold.tolist(), *new[2:], rows.tolist()),
                onefit_from_losses(*LOSSES))
    assert_same(swap_bar(FORMS[form](TABLES[0]), TABLES[1].tolist()), swap_bar(*TABLES))


def test_losses_in_series_and_frames_go_by_position(pd, index):
    series = [pd.Series(v, index=index[: len(v)][::step])  # every column with another index
              for v, step in zip(LOSSES, (1, -1, 1, -1, 1, -1), strict=True)]
    assert_same(onefit_from_losses(*series), onefit_from_losses(*LOSSES))
    nullable = [v.convert_dtypes() for v in series]
    assert_same(onefit_from_losses(*nullable), onefit_from_losses(*LOSSES))
    assert np.array_equal(planned_fold(series[2]), ROWS)
    frames = [pd.DataFrame(table, columns=index) for table in TABLES]
    assert_same(swap_bar(*frames), swap_bar(*TABLES))


def test_the_gaps_of_a_nullable_frame_are_rows_without_a_loss(pd):
    trained = np.random.default_rng(2).random((10, N)) < 0.8
    trained[:, :10] = False
    losses = np.where(trained, np.nan, np.random.default_rng(3).normal(size=(10, N)))
    frame = pd.DataFrame(losses).astype("Float64").mask(trained, pd.NA)
    assert_same(swap_bar(frame, trained), swap_bar(losses, trained))
    frame = pd.DataFrame(TABLES[0]).astype("Float64")
    frame.iloc[1, 7] = pd.NA
    with pytest.raises(ValueError, match="infinite or not a number"):
        swap_bar(frame, TABLES[1])


@pytest.mark.parametrize("kind", ["int8", "int16", "int32", "uint8", "uint16", "uint32", "uint64"])
@pytest.mark.parametrize("folds, rounds", [(5, 2), (12, 2), (17, 2), (20, 20), (120, 2)])
def test_fold_labels_in_every_integer_type(kind, folds, rounds):
    """Twelve folds and more have more than 127 pairs, which do not fit into eight bits."""
    rng, n = np.random.default_rng(folds), max(8 * folds, 200 - 200 % folds)
    table = np.stack([rng.permutation(n) % folds for _ in range(rounds)])
    losses, rows = rng.normal(size=(rounds, n)), planned_fold(table[0])
    assert_same(swap_bar(losses, table.astype(kind)), swap_bar(losses, table))
    assert np.array_equal(planned_fold(table[0].astype(kind)), rows)
    more = losses[0, rows] + 1.0, losses[1, rows] * 0.5, rows
    assert_same(onefit_from_losses(*losses[:2], table[0].astype(kind), *more),
                onefit_from_losses(*losses[:2], table[0], *more))


@quiet
@pytest.mark.parametrize("label", [N, 20261224, 10**12, 2**62])
def test_a_label_that_is_no_fold_is_an_error_and_takes_no_memory(label):
    """A date or an identifier in place of a fold number.  To count up to it takes terabytes."""
    odd = np.where(FOLD == K - 1, label, FOLD)
    with pytest.raises(ValueError, match=r"labelled 0..K-1"):
        planned_fold(odd)
    with pytest.raises(ValueError, match=r"labelled 0..K-1"):
        onefit_from_losses(A, B, odd, *LOSSES[3:])
    with pytest.raises(ValueError, match=f"{N} rows cannot have {label + 1} folds"):
        swap_bar(TABLES[0], np.stack([FOLD, FOLD, odd]))


@pytest.mark.parametrize("folds, sizes", [(10, range(40, 131)), (2, range(8, 21)),
                                          (3, range(12, 31)), (7, [199]), (50, [200, 249])])
def test_every_remainder_agrees_with_the_definition(folds, sizes):
    """101 rows in 10 folds and all others, against the formula written with loops."""
    for n in sizes:
        rng, b = np.random.default_rng(n), n // folds
        fold = rng.permutation(np.r_[np.arange(b * folds) % folds, np.full(n % folds, -1)])
        scored = np.flatnonzero(fold >= 0)
        rows = scored[planned_fold(fold[scored], seed=n)]
        d, change = rng.normal(size=n), rng.normal(size=b)
        bar = onefit_from_losses(d, np.zeros(n), fold, d[rows] - change, np.zeros(b), rows)
        reading = weights = within = 0.0
        for k in range(folds):
            within += np.var(d[fold == k], ddof=1) / folds
            own = change[fold[rows] == k]
            if len(own):
                reading += len(own) * np.var(own, ddof=1) / 2
                weights += len(own) * (b - len(own))
        reading *= (folds - 1) * b / weights
        assert bar["estimate"] == pytest.approx(d[scored].mean(), abs=1e-12)
        assert bar["half"] == pytest.approx(
            2.05 * sqrt((within + reading) / (folds * b)), rel=1e-10)
        assert bar["balanced"] == (n % folds == 0 and b % folds == 0 and b >= 2 * folds)


# ------------------------------------------------------------------- one label per row, or an error
def test_the_classes_for_a_new_fold_as_a_column_or_a_series(pd):
    rows = planned_fold(FOLD, labels=Y)
    assert rows.shape == (N // K,) and len(np.unique(rows)) == N // K
    for labels in (Y[:, None], Y.tolist(), pd.DataFrame({"y": Y}),
                   pd.Series(Y, index=np.arange(N)[::-1])):
        assert np.array_equal(planned_fold(FOLD, labels=labels), rows)


@pytest.mark.parametrize("labels", [
    Y[:-1], np.r_[Y, 0], Y[None], np.stack([Y, Y], axis=1), 1, np.where(Y, np.nan, 0.0),
    np.where(Y, None, "a")], ids=["short", "long", "row", "two columns", "one", "nan", "None"])
def test_classes_that_do_not_belong_to_the_rows_are_an_error(labels):
    with pytest.raises(ValueError, match="one class for every entry of fold, 200 of them"):
        planned_fold(FOLD, labels=labels)


def test_folds_of_your_own_as_a_column_and_by_the_wrong_numbers(index):
    vector = cross_val_ci(TREE, X, Y, cv=FOLD)
    assert_same(cross_val_ci(TREE, X, Y, cv=FOLD[:, None]), vector)
    names = index + N  # of a data frame that was filtered, instead of positions
    pairs = [(names[FOLD != k], names[FOLD == k]) for k in range(K)]
    with pytest.raises(ValueError, match="there are 200 rows, counted from 0; give positions"):
        cross_val_ci(TREE, X, Y, cv=pairs)


# ---------------------------------------------------------------------- gaps and infinite numbers
@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf])
def test_losses_that_are_no_numbers_are_an_error(bad):
    def spoiled(values):
        values = np.array(values, dtype=float)
        values[..., 3] = bad
        return values

    for place in (0, 1, 3, 4):
        table = list(LOSSES)
        table[place] = spoiled(table[place])
        with pytest.raises(ValueError, match="contain NaN or infinite values"):
            onefit_from_losses(*table)
    with pytest.raises(ValueError, match="infinite or not a number"):
        swap_bar(spoiled(TABLES[0]), TABLES[1])
    losses, trained = splits(N, 10)
    if np.isinf(bad):  # nan is a row that the model neither trained on nor scored
        with pytest.raises(ValueError, match="infinite or not a number"):
            swap_bar(spoiled(losses), trained)


@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf])
@pytest.mark.filterwarnings("ignore")
def test_a_target_a_feature_or_a_prediction_that_is_no_number_is_an_error(bad):
    def fit(X, y):
        return lambda X: np.where(X[:, 0] == 2, bad, 0.0)

    hole = np.where(np.arange(N) == 3, bad, 1.0)
    for a, b, table, target in ((Ridge(), Ridge(9.0), X, Z * hole), (fit, fit, X, Z),
                                (Ridge(), Ridge(9.0), X * hole[:, None], Z)):
        with pytest.raises(ValueError, match="(?i)nan|missing|infini|not a number"):
            onefit_bar(a, b, table, target)
        with pytest.raises(ValueError, match="(?i)nan|missing|infini|not a number"):
            compare(a, b, table, target, scoring="neg_mean_squared_error")
        with pytest.raises(ValueError, match="(?i)nan|missing|infini|not a number"):
            cross_val_ci(a, table, target, scoring="neg_mean_squared_error")


def test_a_date_that_is_missing_is_missing():
    """As a group it would join all rows without a date, as a target it would count as -9e18."""
    day = np.arange(N).astype("datetime64[D]")
    day[[3, 4]] = "NaT"
    with pytest.raises(ValueError, match="groups has no entry for 2 rows"):
        cross_val_ci(TREE, X, Y, groups=day)
    with pytest.raises(ValueError, match="y is missing in 2 of 200 rows"):
        cross_val_ci(Ridge(), X, day)


@quiet
@pytest.mark.parametrize("unit", [1e158, 1e200, 1e300])
def test_losses_whose_squares_are_infinite_are_an_error(unit):
    """There was an interval from nan to nan, with the remark that all losses are equal."""
    a, b, fold, new_a, new_b, rows = LOSSES
    with pytest.raises(ValueError, match="too large to be squared"):
        onefit_from_losses(a * unit, b * unit, fold, new_a * unit, new_b * unit, rows)
    with pytest.raises(ValueError, match="too large to be squared"):
        swap_bar(TABLES[0] * unit, TABLES[1])
    with pytest.raises(ValueError, match="too large to be squared"):
        echo_bar(lambda w: A * unit, FOLD)
    for call in (onefit_bar, compare, partial(compare, extra_fits=2)):
        with pytest.raises(ValueError, match="too large to be squared|not a number|finite"):
            call(Ridge(), Ridge(9.0), X, Z * unit, scoring="neg_mean_absolute_error")


@pytest.mark.parametrize("unit", [2.0**-400, 2.0**-260, 2.0**260, 2.0**400])
def test_the_interval_has_the_unit_of_the_losses(unit):
    """The noise of two more fits is a fourth power of the losses.  It became inf or 0 here."""
    a, b, fold, new_a, new_b, rows = LOSSES
    assert onefit_from_losses(a * unit, b * unit, fold, new_a * unit, new_b * unit, rows)[
        "half"] == pytest.approx(unit * onefit_from_losses(*LOSSES)["half"], rel=1e-9)
    assert swap_bar(TABLES[0] * unit, TABLES[1])["half"] == pytest.approx(
        unit * swap_bar(*TABLES)["half"], rel=1e-9)
    for more in (0, 1, 2, 4, "seed"):
        plain, other = (compare(Ridge(), Ridge(90.0), X, Z * u, extra_fits=more,
                                scoring="neg_mean_absolute_error") for u in (1.0, unit))
        assert other.interval == pytest.approx([unit * end for end in plain.interval], rel=1e-9)
        assert other.p_value == pytest.approx(plain.p_value, rel=1e-6)


# --------------------------------------------------------------------- few rows, or all the same
def test_equal_predictions_give_a_width_of_zero_and_favour_nobody():
    nothing = DummyClassifier(strategy="constant", constant=0)
    with pytest.warns(RuntimeWarning, match="width zero and means nothing"):
        bar = onefit_bar(nothing, nothing, X, Y)
    assert bar["within"] == bar["reading"] == bar["half"] == bar["estimate"] == 0
    with pytest.warns(RuntimeWarning, match="width zero and means nothing"):
        bar = onefit_from_losses(A, A, FOLD, A[ROWS], A[ROWS], ROWS)
    assert bar["better"] is None and bar["low"] == bar["high"] == 0
    both = compare(nothing, nothing, X, Y)
    assert both.better is None and both.low < 0 < both.high and both.p_value == 1


SCORES = ("accuracy", "neg_log_loss", "brier_score", "roc_auc", "average_precision", "f1",
          "balanced_accuracy", "matthews_corrcoef", "f1_macro")


@pytest.mark.parametrize("scoring", SCORES)
@pytest.mark.parametrize("positives", [0, 1, 2, 5, 6])
@pytest.mark.parametrize("cv", [2, 5])
def test_a_class_with_next_to_no_rows(scoring, positives, cv):
    """With one row of a class, a training set has none, and the classifier knows one class."""
    y = np.zeros(N, dtype=int)
    y[np.random.default_rng(0).choice(N, positives, replace=False)] = 1
    number_or_words(lambda: cross_val_ci(TREE, X, y, scoring=scoring, cv=cv))
    number_or_words(lambda: compare(TREE, BAYES, X, y, scoring=scoring, cv=cv))
    if scoring in SCORES[:3]:
        number_or_words(lambda: onefit_bar(TREE, BAYES, X, y, scoring=scoring, cv=cv))


def test_a_class_that_a_training_set_lacks_is_named_as_the_reason():
    y = (np.arange(N) == 7).astype(int)
    for scoring in ("f1", "average_precision"):
        with pytest.raises(ValueError, match="every training set needs all classes"):
            cross_val_ci(TREE, X, y, scoring=scoring)
    with pytest.raises(ValueError, match="needs two classes or more, .* are of the class 0"):
        cross_val_ci(TREE, X, y, scoring="neg_log_loss")


def test_two_folds_and_folds_of_two_rows():
    assert number_or_words(lambda: onefit_bar(TREE, BAYES, X[:8], Y[:8], cv=2))
    for call in (lambda cv: compare(Ridge(), Ridge(9.0), X[:40], Z[:40], cv=cv),
                 lambda cv: cross_val_ci(Ridge(), X[:40], Z[:40], cv=cv)):
        assert number_or_words(lambda call=call: call(2))
        assert number_or_words(lambda call=call: call(20))
    with pytest.raises(ValueError, match="folds of four rows or more, not 2"):
        onefit_bar(Ridge(), Ridge(9.0), X[:40], Z[:40], cv=20)


# --------------------------------------------------------------------------------- the file reader
def lines(**columns):
    names = [name.rstrip("+") for name in columns]  # y_pred+ is a second column y_pred
    rows = zip(*columns.values(), strict=True)
    return "\n".join([",".join(names), *(",".join(map(str, row)) for row in rows)]) + "\n"


def ask(folder, capsys, text, *options):
    file = folder / "predictions.csv"
    file.write_bytes(text if isinstance(text, bytes) else text.encode("utf-8"))
    code = main(["audit", str(file), *options])
    out, err = capsys.readouterr()
    return code, out + err


GUESS = np.where(np.arange(N) % 4 == 0, 1 - Y, Y)


def test_two_columns_with_one_name(tmp_path, capsys, pd):
    """The second one silently replaced the first, and an accuracy of 0.75 became one of 0.25."""
    one = dict(fold=FOLD, y_true=Y, y_pred=GUESS)
    code, plain = ask(tmp_path, capsys, lines(**one))
    assert code == 0 and "accuracy 0.750" in plain
    code, words = ask(tmp_path, capsys, lines(**one, **{"y_pred+": 1 - GUESS}))
    assert code == 2 and "2 columns are named 'y_pred' and differ" in words
    merged = lines(**one, **{"fold+": FOLD, "y_true+": Y, "+": Y, "++": GUESS})
    assert ask(tmp_path, capsys, merged) == (0, plain)
    frame = pd.DataFrame(one)
    twice = pd.concat([frame, frame], axis=1)
    assert audit(twice).interval == audit(frame).interval
    with pytest.raises(ValueError, match="2 columns are named 'y_pred' and differ"):
        audit(pd.concat([frame, 1 - frame[["y_pred"]]], axis=1))


def test_identifiers_with_an_underscore_stay_apart(tmp_path, capsys):
    """Python reads 1_12 and 11_2 as the same number, 112."""
    patient = [f"{site}_{number}" for site in (1, 11) for number in range(1, 21)]
    who, fold = np.repeat(patient, 5), np.repeat(np.arange(40) % 5, 5)
    text = lines(patient=who, fold=fold, y_true=Y, y_pred=GUESS)
    code, words = ask(tmp_path, capsys, text)
    assert code == 0 and f"{len(set(who))} groups" in words
    assert len({int(name) for name in who}) < len(set(who))


def test_infinite_entries_and_columns_of_a_matrix(tmp_path, capsys):
    truth = Y.astype(float)
    truth[3] = np.inf
    code, words = ask(tmp_path, capsys, lines(fold=FOLD, y_true=truth, y_pred=GUESS))
    assert code == 2 and "'y_true' has infinite entries" in words
    plain = audit({"fold": FOLD, "y_true": Y, "y_pred": GUESS})
    column = audit({"fold": FOLD[:, None], "y_true": Y[:, None], "y_pred": GUESS[:, None]})
    assert column.interval == plain.interval
    with pytest.raises(ValueError, match="columns of one length"):
        audit({"fold": FOLD, "y_true": Y, "y_pred": 1})


def test_one_wrong_prediction_in_a_row_beyond_folds_of_equal_size():
    """Five and four rows.  Without the only wrong one there was a division by zero."""
    truth, fold = np.arange(9) + 0.5, np.arange(9) % 2
    for wrong in range(9):
        found = audit({"fold": fold, "y_true": truth, "y_pred": truth + (np.arange(9) == wrong)})
        assert isfinite(found.low) and found.low < found.high


def test_predictions_that_exploded_are_an_error():
    """They gave an interval from -inf to inf if the folds had very different sizes."""
    for fold in (FOLD, np.minimum(np.arange(N) // 20, 4)):
        with pytest.raises(ValueError, match="too large to be squared"):
            audit({"fold": fold, "y_true": Z, "y_pred": 1e90 * A})


def test_a_damaged_file_ends_in_one_line_and_no_traceback(tmp_path, capsys):
    rng, text = np.random.default_rng(0), lines(fold=FOLD, y_true=Y, y_pred=GUESS).encode()
    pieces = [b"", b"\0", b"\n", b",", b";", b'"', b"_", b"\xff", b"nan", b"-inf", b"1e999",
              b"9" * 40]
    codes = []
    for _ in range(150):
        damaged = text
        for _ in range(rng.integers(1, 4)):
            start = rng.integers(len(damaged)) if rng.random() < 0.6 else rng.integers(30)
            end = start + rng.integers(0, 3)
            damaged = damaged[:start] + pieces[rng.integers(len(pieces))] + damaged[end:]
        code, words = ask(tmp_path, capsys, damaged)
        codes.append(code)
        if code:
            assert code == 2 and words.startswith("cvtrace: ") and words.count("\n") == 1
    assert {0, 2} == set(codes)


# --------------------------------------------------------------------------------- everything mixed
ODD = np.array([0, 1, -1, 1e-300, 1e-160, 1e-80, 1e80, 1e154, 1e300, np.nan, np.inf])


@pytest.mark.parametrize("seed", range(25))
def test_random_tables_give_an_interval_or_a_reason(seed):
    rng = np.random.default_rng(seed)

    def some(*shape):
        values = rng.normal(size=shape) * 10.0 ** rng.integers(-3, 4)
        return rng.choice([values, np.round(values), values > 0, 0 * values, rng.choice(ODD, shape),
                           np.where(rng.random(shape) < 0.02, rng.choice(ODD), values)])

    ends = []
    for _ in range(12):
        folds, b, rounds = rng.integers(2, 12), rng.integers(2, 20), rng.integers(2, 12)
        n = folds * b + rng.integers(3) * rng.integers(2)
        table = np.stack([rng.permutation(n) % folds for _ in range(rounds)])
        rows = rng.permutation(n)[:b]
        ends.append(number_or_words(lambda table=table: swap_bar(some(*table.shape), table)))
        ends.append(number_or_words(lambda table=table: swap_bar(some(*table.shape), table > 0)))
        ends.append(number_or_words(lambda n=n, b=b, fold=table[0], rows=rows: onefit_from_losses(
            some(n), some(n), fold, some(b), some(b), rows)))
    assert None in ends and any(ends)


# ------------------------------------------------------------------------------------- long tables
def splits(n, models, share=0.2):
    rng = np.random.default_rng(0)
    trained = np.ones((models, n), dtype=bool)
    for line in trained:
        line[rng.permutation(n)[: int(share * n)]] = False
    return rng.normal(size=n) + 0.3 * rng.normal(size=(models, n)), trained


def test_random_splits_of_a_long_table_fit_into_the_memory():
    """The table has 2 MB.  Blocks of 334 rows against all others took 600 MB for it."""
    table = splits(54_000, 4, share=0.5)
    tracemalloc.start()
    try:
        bar = swap_bar(*table)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert 0 < bar["half"] < 0.1 and peak < 100e6


def test_the_size_of_the_blocks_is_no_part_of_the_result(monkeypatch):
    table, cut = splits(1000, 60), np.array_split
    plain = swap_bar(*table)
    assert plain["method"] == "read"
    monkeypatch.setattr(np, "array_split", lambda rows, parts: cut(rows, len(rows)))
    single = swap_bar(*table)
    for name in ("estimate", "half", "ratio", "noise_sd"):
        assert single[name] == pytest.approx(plain[name], rel=1e-9)


def test_a_million_losses_take_seconds_and_little_memory():
    n = 1_000_000
    rng = np.random.default_rng(0)
    fold = rng.permutation(n) % 5
    a, b, rows = rng.random(n), rng.random(n), planned_fold(fold)
    tracemalloc.start()
    try:
        bar = onefit_from_losses(a, b, fold, a[rows], b[rows] + 0.1, rows)
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    assert 0 < bar["half"] < 0.01 and peak < 50 * 8 * n
