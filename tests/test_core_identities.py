"""Exact identities behind the estimator, each checked against independent brute force."""

import getpass
import math
import re
import socket
import zipfile
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np
import pytest

import cvtrace as cv
from cvtrace.models import BlackBox, LossDifference, OneStepNet, Ridge, one_step_trace

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def rng():
    return np.random.default_rng(20270101)


# ------------------------------------------------------------------ 1. fixed predictors
@pytest.mark.parametrize("K", [2, 5, 10])
def test_fixed_predictor_has_zero_trace(rng, K):
    X, y = rng.normal(size=(60, 7)), rng.normal(size=60)
    w = rng.normal(size=7)
    for learner in (lambda A, b: lambda Z: np.full(len(Z), 0.3), lambda A, b: lambda Z: Z @ w):
        result = cv.cv_trace(BlackBox(learner), X, y, K, method="refit")
        assert abs(result.C) < 1e-15
        assert np.abs(result.q).max() < 1e-15
        assert result.variance() == pytest.approx(result.D, rel=1e-15)


# ------------------------------------------------------------------ 2. ridge deletion
def _ridge_losses(X, Y, train, test, lam, size):
    A = X[train]
    w = np.linalg.solve(A.T @ A + lam * size * np.eye(X.shape[1]), A.T @ Y[train])
    return ((Y[test] - X[test] @ w) ** 2).reshape(len(test), -1).sum(axis=1)


def _brute_force_table(X, Y, folds, lam):
    n, L = len(X), len(X) - folds.shape[1]
    table, losses = np.zeros((n, n)), np.empty(n)
    for t, test in enumerate(folds):
        train = np.delete(folds, t, axis=0).ravel()
        losses[test] = _ridge_losses(X, Y, train, test, lam, L)
        for j in train:
            table[test, j] = losses[test] - _ridge_losses(X, Y, train[train != j], test, lam, L)
    return losses, table


@pytest.mark.parametrize("form", ["primal", "dual", "auto"])
@pytest.mark.parametrize("d", [4, 24, 55])
@pytest.mark.parametrize("outputs", [None, 3])
def test_ridge_deletion_matches_all_refits(rng, form, d, outputs):
    n, K, lam = 30, 5, 0.5
    X = rng.normal(size=(n, d)) / np.sqrt(d)
    Y = rng.normal(size=n if outputs is None else (n, outputs))
    folds = cv.fold_indices(n, K, 3)
    losses, table = _brute_force_table(X, Y, folds, lam)
    model = Ridge(lam, form)
    for t, test in enumerate(folds):
        train = np.delete(folds, t, axis=0).ravel()
        fit = model.fit(X[train], Y[train])
        delta = fit.delta(X[test], Y[test], np.arange(len(train)))
        assert np.abs(delta - table[np.ix_(test, train)]).max() < 1e-12
    result = cv.cv_trace(model, X, Y, K, folds=folds)
    expected, q = cv.cross_fold_trace(table, folds)
    assert abs(result.C - expected) < 1e-12
    assert np.abs(result.q - q).max() < 1e-12
    assert np.abs(result.losses - losses).max() < 1e-12
    assert np.abs(result.column_sums - table.sum(axis=0)).max() < 1e-12


# ------------------------------------------------------------------ 3. one-step network
def _train_one_step(X, y, W, a, tau, size):
    """Plain one-step training loop, written without the package."""
    W1, a1 = W.copy(), a.copy()
    for xi, yi in zip(X, y, strict=True):
        h = np.tanh(W @ xi)
        rho = yi / (1 + math.exp(yi * (a @ h)))
        a1 = a1 + tau / size * rho * h
        W1 = W1 + tau / size * rho * np.outer(a * (1 - h**2), xi)
    return W1, a1


@pytest.mark.parametrize("width,d", [(1, 6), (3, 5), (4, 40)])
def test_one_step_network_matches_all_refits(rng, width, d):
    n, K, tau = 20, 4, 1.75
    X, y = rng.normal(size=(n, d)), rng.choice([-1.0, 1.0], n)
    W, a = rng.normal(size=(width, d)) / np.sqrt(d), rng.normal(size=width)
    folds = cv.fold_indices(n, K)
    L = n - n // K

    def brier(weights, test):
        margin = y[test] * (np.tanh(X[test] @ weights[0].T) @ weights[1])
        return 1 / (1 + np.exp(margin)) ** 2

    table = np.zeros((n, n))
    for t, test in enumerate(folds):
        train = np.delete(folds, t, axis=0).ravel()
        full = brier(_train_one_step(X[train], y[train], W, a, tau, L), test)
        for j in train:
            keep = train[train != j]
            table[test, j] = full - brier(_train_one_step(X[keep], y[keep], W, a, tau, L), test)
    result = cv.cv_trace(OneStepNet(width, tau, init=(W, a)), X, y, K)
    expected, q = cv.cross_fold_trace(table, folds)
    assert abs(result.C - expected) < 1e-12
    assert np.abs(result.q - q).max() < 1e-12


def test_one_step_moment_trace_rational_constant():
    """The fold-moment formula and the pair sum agree in exact arithmetic."""
    K, b, r, d, tau = 3, 4, 2, 7, Fraction(7, 4)
    n, L = K * b, (K - 1) * b
    folds = np.arange(n).reshape(K, b)
    psi = np.array([[Fraction((i + 1) * (-1) ** i, 3), Fraction(2 * i - 3, 5)] for i in range(n)])
    v = np.array([
        [[Fraction(i + 2 * s + 1, 4), Fraction((-1) ** (i + s) * (s + 2), 3)] for s in range(K)]
        for i in range(n)
    ])
    assert psi.shape == (n, r) and v.shape == (n, K, r)
    pair_sum = sum(
        (psi[i] @ v[j, i // b]) * (psi[j] @ v[i, j // b])
        for i in range(n) for j in range(n) if i // b != j // b
    )
    golden = Fraction(22628053, 1105920)
    assert Fraction(d, n * L * L) * tau**2 * pair_sum == golden
    assert one_step_trace(psi, v, tau, d, folds) == golden


# ------------------------------------------------------------------ 4. unbiased at L - 1
def _random_loss(rng, values):
    """An arbitrary symmetric learner: a random loss for every (point, training multiset)."""
    memory = {}

    def loss(z, training):
        key = (z, len(training), tuple(np.bincount(training, minlength=values)))
        if key not in memory:
            memory[key] = Fraction(int(rng.integers(-9, 10)), int(rng.integers(1, 5)))
        return memory[key]

    return loss


@pytest.mark.parametrize("K,b,values", [(2, 2, 2), (2, 3, 2), (3, 2, 2), (2, 2, 3), (4, 2, 2)])
def test_trace_is_exactly_unbiased_at_training_size_minus_one(rng, K, b, values):
    """E[C] equals the cross-fold covariance at training size L - 1, by full enumeration.

    The covariance is that of two risk-centred losses whose training sets share the other
    ``(K-2) b`` points and each contain the other's validation point.
    """
    n, L = K * b, (K - 1) * b
    weights = [Fraction(int(w)) for w in rng.integers(1, 6, size=values)]
    weights = [w / sum(weights) for w in weights]
    loss = _random_loss(rng, values)
    folds = np.arange(n).reshape(K, b)

    def risk(training):
        return sum(p * loss(z, training) for z, p in enumerate(weights))

    left = 0.0
    for sample in product(range(values), repeat=n):
        sample = np.array(sample)
        table = np.zeros((n, n))
        for t, test in enumerate(folds):
            train = np.delete(folds, t, axis=0).ravel()
            for i in test:
                full = loss(sample[i], sample[train])
                for j in train:
                    table[i, j] = full - loss(sample[i], sample[train[train != j]])
        C, _ = cv.cross_fold_trace(table, folds)
        left += float(math.prod(weights[z] for z in sample)) * C

    common, private = (K - 2) * b, b - 2
    covariance = Fraction(0)
    for draw in product(range(values), repeat=2 + common + 2 * private):
        u, v, rest = draw[0], draw[1], list(draw[2:])
        shared = rest[:common]
        first = np.array(shared + rest[common : common + private] + [v])
        second = np.array(shared + rest[common + private :] + [u])
        assert len(first) == L - 1
        covariance += (
            math.prod(weights[z] for z in draw)
            * (loss(u, first) - risk(first)) * (loss(v, second) - risk(second))
        )
    assert left == pytest.approx(float(L * covariance), rel=1e-11, abs=1e-11)


def test_within_fold_part_and_trace_match_simulated_variance(rng):
    """n Var(CV - average fitted risk) = E[D + C], by Monte Carlo with known risks.

    The 4% allowance covers the change of the covariance between training sizes L - 1 and L.
    """
    n, d, K, lam, reps = 40, 30, 5, 0.5, 2500
    beta = np.full(d, 1 / np.sqrt(d))
    model, folds = Ridge(lam), cv.fold_indices(n, K)
    error, estimate = np.empty(reps), np.empty(reps)
    for r in range(reps):
        X = rng.normal(size=(n, d))
        y = X @ beta + rng.normal(size=n)
        result = cv.cv_trace(model, X, y, K)
        risks = []
        for t in range(K):
            train = np.delete(folds, t, axis=0).ravel()
            w = model.fit(X[train], y[train]).coef[:, 0]
            risks.append(1 + ((w - beta) ** 2).sum())
        error[r] = n * (result.estimate - np.mean(risks)) ** 2
        estimate[r] = result.D + result.C
    gap = error - estimate
    assert abs(gap.mean()) < 4 * gap.std(ddof=1) / np.sqrt(reps) + 0.04 * error.mean()


@pytest.mark.parametrize("m", [1, 2])
def test_subsampled_trace_is_unbiased_over_the_design(rng, m):
    X, y = rng.normal(size=(12, 3)), rng.normal(size=12)
    folds = cv.fold_indices(12, 3)
    exact = cv.cv_trace(Ridge(), X, y, 3).C

    def fit_predict(A, b):  # same penalty as Ridge(0.5) with L = 8
        w = np.linalg.solve(A.T @ A + 4 * np.eye(3), A.T @ b)
        return lambda Z: Z @ w

    refit = BlackBox(fit_predict)
    for model in (refit, _RidgeWithBadControl()):
        draws = np.array([
            cv.models.subsample_trace(model, X, y, folds, m, seed).C for seed in range(1500)
        ])
        assert abs(draws.mean() - exact) < 4.5 * draws.std(ddof=1) / np.sqrt(len(draws))
    full = cv.models.subsample_trace(refit, X, y, folds, 4, 0)
    assert full.C == pytest.approx(exact, rel=1e-11)


class _RidgeWithBadControl(Ridge):
    """Exact refits combined with a deliberately wrong control table."""

    def fit(self, X, y, nominal_size=None):
        fit = super().fit(X, y, nominal_size)
        exact = fit.delta
        fit.delta = lambda Z, u, cols: 0.4 * exact(Z, u, cols) + 0.1 * np.outer(u, cols)
        return fit


# ------------------------------------------------------------------ 5. the sharp constant
def test_mu_exact_values():
    assert cv.mu_bound(5, 12, exact=True) == Fraction(1904, 1081)
    assert cv.mu_limit(5, exact=True) == Fraction(27, 16)
    assert cv.mu_limit(2) == 1 and all(cv.mu_bound(2, b) == 1 for b in (1, 2, 9))
    assert cv.mu_bound(5, 10**5) == pytest.approx(27 / 16, abs=1e-4)


@pytest.mark.parametrize("K", range(2, 13))
def test_mu_is_the_maximum_over_orders(K):
    for b in (1, 2, 3, 7, 20):
        L, shared = (K - 1) * b, (K - 2) * b
        weights = [
            Fraction(k * math.comb(shared, k - 1), math.comb(L - 1, k - 1))
            for k in range(1, L + 1)
        ]
        assert cv.mu_bound(K, b, exact=True) == max(weights)
        assert cv.mu_bound(K, b, exact=True) >= cv.mu_limit(K, exact=True)


# ------------------------------------------------------------------ further core properties
def test_chunked_trace_equals_dense_trace(rng):
    folds = cv.fold_indices(42, 6, 1)
    table = rng.normal(size=(42, 42))
    C, q, sums = cv.chunked_trace(lambda t, s: table[np.ix_(folds[t], folds[s])], folds)
    dense, q_dense = cv.cross_fold_trace(table, folds)
    assert C == pytest.approx(dense, rel=1e-12)
    assert np.allclose(q, q_dense, atol=1e-12)
    off = table.copy()
    for rows in folds:
        off[np.ix_(rows, rows)] = 0
    assert np.allclose(sums, off.sum(axis=0), atol=1e-12)


def test_chunked_trace_does_not_allocate_the_full_table():
    import tracemalloc

    n, K = 6000, 5
    rng = np.random.default_rng(0)
    X = rng.normal(size=(n, 3))
    y = X[:, 0] + rng.normal(size=n)
    tracemalloc.start()
    cv.cv_trace(Ridge(), X, y, K)
    peak = tracemalloc.get_traced_memory()[1]
    tracemalloc.stop()
    assert peak < 0.8 * 8 * n * n  # K = 5 keeps several (n/5) x (n/5) blocks, never n x n


def test_paired_trace_decomposition(rng):
    X = rng.normal(size=(50, 20))
    y = X[:, 0] + rng.normal(size=50)
    a, b = Ridge(0.1), Ridge(2.0)
    folds = cv.fold_indices(50, 5)

    def centred(model):
        out = np.zeros((50, 50))
        for t, test in enumerate(folds):
            train = np.delete(folds, t, axis=0).ravel()
            delta = model.fit(X[train], y[train]).delta(X[test], y[test], np.arange(40))
            out[np.ix_(test, train)] = (delta - delta.mean(axis=0)) * 10 / 9
        return out

    A, B = centred(a), centred(b)
    expected = (np.sum(A * A.T) + np.sum(B * B.T) - 2 * np.sum(A * B.T)) / 50
    difference = cv.cv_trace(LossDifference(a, b), X, y, 5)
    assert difference.C == pytest.approx(expected, rel=1e-10)
    test = cv.paired_cv_test(a, a, X, y)
    assert test.p_value == 1.0 and test.difference == 0.0


def test_intervals_and_links():
    lo, hi = cv.studentized_interval(0.2, 0.01, 1.96)
    assert (lo, hi) == pytest.approx((0.1804, 0.2196))
    for link in ("log", "logit"):
        a, b = cv.studentized_interval(0.2, 0.001, 1.96, link)
        assert a == pytest.approx(0.2 - 0.00196, abs=1e-5)
        assert b == pytest.approx(0.2 + 0.00196, abs=1e-5)
        a, b = cv.studentized_interval(0.02, 0.02, 1.96, link)
        assert 0 < a < 0.02 < b
    assert cv.studentized_interval(0.98, 0.05, 1.96, "logit")[1] < 1
    with pytest.raises(ValueError):
        cv.studentized_interval(0.2, 0.01, 1.96, "probit")


def test_clip_and_degrees_of_freedom(rng):
    K, b = 5, 10
    mu = cv.mu_bound(K, b)
    assert cv.clip_variance(1.0, 99.0, K, b) == pytest.approx(1 + mu)
    assert cv.clip_variance(1.0, -99.0, K, b) == 0
    assert cv.clip_variance(1.0, -99.0, K, b, lower=0.75) == pytest.approx(0.75)
    assert cv.clip_variance(1.0, 0.3, K, b) == pytest.approx(1.3)
    # Without a cross-fold part, Gaussian losses give nearly the pooled n - K.
    values = [cv.satterthwaite_df(rng.normal(size=500), np.zeros(500), K) for _ in range(50)]
    assert np.mean(values) == pytest.approx(495, rel=0.08)


def test_input_validation(rng):
    X, y = rng.normal(size=(23, 3)), rng.normal(size=23)
    with pytest.raises(ValueError, match="multiple"):
        cv.cv_trace(Ridge(), X, y, 5)
    with pytest.raises(ValueError, match="partitions"):
        cv.cv_trace(Ridge(), X[:20], y[:20], folds=np.zeros((5, 4), dtype=int))
    with pytest.raises(ValueError, match="deletion"):
        cv.cv_trace(BlackBox(lambda A, b: lambda Z: Z[:, 0]), X[:20], y[:20], method="analytic")


# ------------------------------------------------------------------ 6. repository hygiene
HOME_PATH = re.compile(r"(?:/(?:home|Users)/|[A-Z]:[\\/]+Users[\\/]+)[^\\/\s]+", re.I)
EMAIL = re.compile(r"\b[\w.+-]+@[\w.-]+\.[a-z]{2,}\b", re.I)
PROFILE = re.compile(
    r"(?:github|gitlab|bitbucket)\.(?:com|org)[:/]"
    r"(?!leanprover(?:-community)?/|Polarnova/ProbabilityApproximation\b|YuanheZ/lean-stat-learning-theory\b"
    r"|pytorch/vision\b|stephenbates19/nestedcv\b)"
    r"[\w.-]+/",
    re.I,
)
#: names of users and computers that are ordinary words
GENERAL = {"runner", "admin", "ubuntu", "linux", "debian", "fedora", "docker", "python", "student",
           "guest", "default", "compute", "server", "desktop", "laptop", "localhost"}


def _unpacked(path):
    """What an ``.npz`` can say: names, notes, types, and every array but those of floats.

    The bytes of floats, and compressed bytes, look like a short address now and then.
    """
    with zipfile.ZipFile(path) as z:
        parts = [z.comment, *(note for info in z.infolist() for note in (
            info.filename.encode(), info.comment, info.extra))]
    with np.load(path, allow_pickle=False) as arrays:
        for array in arrays.values():
            parts += [str(array.dtype).encode()]
            parts += [] if array.dtype.kind == "f" else [
                "\n".join(array.ravel()).encode() if array.dtype.kind == "U" else array.tobytes()]
    return b"\n".join(parts)


def _text_files():
    skip = {
        "__pycache__", ".git", ".pytest_cache", ".ruff_cache", ".ipynb_checkpoints", ".venv",
        "venv", ".lake", "data", "results", "build", "dist", "cvtrace.egg-info",
    }
    for path in sorted(ROOT.rglob("*")):
        relative = path.relative_to(ROOT)
        if path.is_file() and not skip.intersection(relative.parts):
            data = _unpacked(path) if path.suffix == ".npz" else path.read_bytes()
            yield relative, data.decode("utf-8", "replace")


def test_no_personal_home_directory_in_repository():
    files = list(_text_files())
    assert len(files) >= 20
    named_release = (ROOT / "CITATION.cff").exists()
    metadata_files = {"CITATION.cff", "README.md", "pyproject.toml"} if named_release else set()
    patterns = [HOME_PATH, EMAIL, PROFILE]
    here = getpass.getuser(), socket.gethostname()
    for identity in here:
        if len(identity) >= 5 and identity.lower() not in GENERAL:
            patterns.append(re.compile(rf"\b{re.escape(identity)}\b", re.I))
    hits = [
        str(name)
        for name, text in files
        if any(
            rule.search(f"{name}\n{text}")
            for rule in ([HOME_PATH] if str(name) in metadata_files else patterns)
        )
    ]
    assert not hits, f"private path, address or profile, or one of {here} as a word, in {hits}"
    license_text = (ROOT / "LICENSE").read_text()
    assert license_text.startswith("MIT License\n\nCopyright (c) 2026 The cvtrace authors\n")


def test_text_inside_a_compressed_array_is_seen(tmp_path):
    address = "someone" + "@cvtrace.invalid"
    np.savez_compressed(tmp_path / "a.npz", names=np.array([address] * 50, dtype="S"))
    assert address.encode() not in (tmp_path / "a.npz").read_bytes()
    assert EMAIL.search(_unpacked(tmp_path / "a.npz").decode("utf-8", "replace"))


def test_home_directory_pattern():
    for root in ("home", "Users"):
        assert HOME_PATH.search("/".join(["", root, "someone", "file"]))
    assert not HOME_PATH.search("https://scikit-learn.org/home")
    assert HOME_PATH.search("\\".join(["C:", "Users", "someone", "file"]))
    assert EMAIL.search("someone" + "@cvtrace.invalid")
    assert PROFILE.search("github" + ".com/someone/project")
