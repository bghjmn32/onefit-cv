"""Confidence intervals for K-fold cross-validation that account for cross-fold dependence.

Start with :func:`cross_val_ci`, which replaces ``cross_val_score``, :func:`compare` for two models,
and :func:`audit` for old predictions in a file. Networks are in :mod:`cvtrace.torch`. The other
names are the parts they are made of.

Modules are loaded when one of their names is first used, so that ``import cvtrace`` is fast.
"""

from importlib import import_module
from typing import TYPE_CHECKING

__version__ = "0.1.0"

#: module of every public name
_HOME = {
    "_audit": ("AuditReport", "NextFit", "audit"),
    "_ci": ("CrossValCI", "cross_val_ci"),
    "_compare": ("ChanceTest", "Comparison", "compare", "test_against_chance"),
    "_scoring": ("supported_scores",),
    "_selfcheck": ("SelfCheck", "selfcheck"),
    "api": ("as_model", "cv_trace"),
    "bridge": ("ZeroBridge",),
    "core": (
        "CVTraceResult", "IntervalReport", "chunked_trace", "clip_variance", "cross_fold_trace",
        "fold_indices", "instability_ratio", "mu_bound", "mu_limit", "overlap_floor",
        "satterthwaite_df", "studentized_interval", "within_fold_variance",
    ),
    "echo": ("echo_bar",),
    "echo_metric": ("metric_bar",),
    "models": (
        "BaggedEnsemble", "BlackBox", "ElasticNet", "KernelRidge", "Lasso", "Logistic",
        "NearestNeighbors", "OneStepNet", "Ridge", "Standardized", "TrajectoryNet",
        "fixed_risk_variance", "paired_cv_test", "select_winner",
    ),
    "onefit": ("onefit_bar", "onefit_from_losses"),
    "paired_score": ("paired_score_interval",),
    "swap": ("planned_fold", "swap_bar"),
    "units": ("block_units", "group_units", "row_weights", "unit_fit", "unit_losses"),
}
_MODULE_OF = {name: module for module, names in _HOME.items() for name in names}
_SUBMODULES = ("api", "baselines", "bridge", "core", "echo", "echo_metric", "metrics", "models",
               "onefit", "paired_score", "size", "swap", "units")

__all__ = sorted([*_MODULE_OF, "baselines", "models"])


def __getattr__(name):
    if name in _MODULE_OF:
        value = getattr(import_module(f".{_MODULE_OF[name]}", __name__), name)
    elif name in _SUBMODULES:
        value = import_module(f".{name}", __name__)
    else:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    globals()[name] = value
    return value


def __dir__():
    return sorted({*globals(), *__all__, *_SUBMODULES})


if TYPE_CHECKING:  # the same names for type checkers and editors
    from . import baselines as baselines
    from . import models as models
    from ._audit import AuditReport as AuditReport
    from ._audit import NextFit as NextFit
    from ._audit import audit as audit
    from ._ci import CrossValCI as CrossValCI
    from ._ci import cross_val_ci as cross_val_ci
    from ._compare import ChanceTest as ChanceTest
    from ._compare import Comparison as Comparison
    from ._compare import compare as compare
    from ._compare import test_against_chance as test_against_chance
    from ._scoring import supported_scores as supported_scores
    from ._selfcheck import SelfCheck as SelfCheck
    from ._selfcheck import selfcheck as selfcheck
    from .api import as_model as as_model
    from .api import cv_trace as cv_trace
    from .bridge import ZeroBridge as ZeroBridge
    from .core import CVTraceResult as CVTraceResult
    from .core import IntervalReport as IntervalReport
    from .core import chunked_trace as chunked_trace
    from .core import clip_variance as clip_variance
    from .core import cross_fold_trace as cross_fold_trace
    from .core import fold_indices as fold_indices
    from .core import instability_ratio as instability_ratio
    from .core import mu_bound as mu_bound
    from .core import mu_limit as mu_limit
    from .core import overlap_floor as overlap_floor
    from .core import satterthwaite_df as satterthwaite_df
    from .core import studentized_interval as studentized_interval
    from .core import within_fold_variance as within_fold_variance
    from .echo import echo_bar as echo_bar
    from .echo_metric import metric_bar as metric_bar
    from .models import BaggedEnsemble as BaggedEnsemble
    from .models import BlackBox as BlackBox
    from .models import ElasticNet as ElasticNet
    from .models import KernelRidge as KernelRidge
    from .models import Lasso as Lasso
    from .models import Logistic as Logistic
    from .models import NearestNeighbors as NearestNeighbors
    from .models import OneStepNet as OneStepNet
    from .models import Ridge as Ridge
    from .models import Standardized as Standardized
    from .models import TrajectoryNet as TrajectoryNet
    from .models import fixed_risk_variance as fixed_risk_variance
    from .models import paired_cv_test as paired_cv_test
    from .models import select_winner as select_winner
    from .onefit import onefit_bar as onefit_bar
    from .onefit import onefit_from_losses as onefit_from_losses
    from .paired_score import paired_score_interval as paired_score_interval
    from .swap import planned_fold as planned_fold
    from .swap import swap_bar as swap_bar
    from .units import block_units as block_units
    from .units import group_units as group_units
    from .units import row_weights as row_weights
    from .units import unit_fit as unit_fit
    from .units import unit_losses as unit_losses
