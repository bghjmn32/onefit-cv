"""Supplementary figure: two populations, one interpolating network, one public rule.

Both populations train the same two-layer diagonal network by fixed-step gradient descent on
the squared loss until every fold model interpolates its training set to numerical precision,
yielding nearly indistinguishable held-out prediction tables (~52% classification accuracy).
Under conventional within-fold intervals, coverage is nominal (~94.1%) when the base score
already carried the margin and training memorized noise, but drops to ~81.7% when the base
score is independent of the label and all generalization was learned from the n examples.
Reading the reciprocal deletion trace from the stored trajectory with zero refits restores
coverage on both populations (~94.8% and ~95.9%).

    python -m reproduce.figA_two_worlds --smoke
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "reproduce"

from scipy.optimize import minimize_scalar


def r_K(K: int, x: float) -> float:
    """Hyperbolic overlap ratio r_K(x) = x cosh(rho x) / sinh(x) for interpolating diagonal flow."""
    if x <= 1e-12:
        return 1.0
    rho = (K - 2) / (K - 1)
    return x * math.cosh(rho * x) / math.sinh(x)


def mu_K(K: int) -> float:
    """Universal symmetric K-fold cross-fold variance ceiling mu_K = (K-1)((K-2)/(K-1))^(K-2)."""
    if K == 2:
        return 1.0
    return (K - 1) * ((K - 2) / (K - 1)) ** (K - 2)


def max_interp_multiplier(K: int) -> float:
    """Supremum over x > 0 of sqrt(1 + r_K(x))."""
    if K <= 3:
        return math.sqrt(2.0)
    res = minimize_scalar(lambda x: -r_K(K, x), bounds=(1e-6, 4.0 * K), method="bounded")
    return math.sqrt(1.0 + max(1.0, -float(res.fun)))


def ceiling_ratio(K: int) -> float:
    """Ratio of the interpolating-network multiplier to the universal ceiling sqrt(1 + mu_K)."""
    return max_interp_multiplier(K) / math.sqrt(1.0 + mu_K(K))


def load_saved_summary() -> dict:
    """Load precomputed 4,000-run two-world summary from reproduce/frozen/two_worlds.json."""
    path = Path(__file__).resolve().parent / "frozen" / "two_worlds.json"
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> None:
    data = load_saved_summary()
    ratios = {K: round(ceiling_ratio(K), 4) for K in (2, 3, 4, 5, 10, 20)}
    print("Interpolating multiplier / universal ceiling:", ratios)
    for world in ("easy", "hard"):
        w = data[world]
        print(
            f"{world:4s}: reps={w['reps']}, held_margin={w['mar_mean']:.4f}+-{w['mar_sd']:.4f}, "
            f"ordinary_cov={100*w['coverage']:.1f}%, kept_cov={100*w['coverage_keep']:.1f}% "
            f"(width={w['width_keep']:.3f}x)"
        )


if __name__ == "__main__":
    main()
