"""Common interface of the perturbation models.

A *model* is a configured learner.  ``model.fit(X, y)`` returns a *fit*, which knows how to

* evaluate its loss on new points (``losses``), and
* report how much each of those losses changes when single training points are deleted
  (``delta``), without refitting.

For native penalised models deleting a point removes its term from the training objective.
The normaliser and the penalty keep the value they had with all ``L`` training points.
"""

from __future__ import annotations

import sys
from abc import ABC, abstractmethod
from collections import OrderedDict
from collections.abc import Callable, Mapping, Sequence, Set
from decimal import Decimal
from enum import Enum
from fractions import Fraction
from hashlib import blake2b
from itertools import chain
from re import Pattern
from types import (
    BuiltinFunctionType,
    EllipsisType,
    FunctionType,
    GetSetDescriptorType,
    MemberDescriptorType,
    MethodDescriptorType,
    MethodType,
    ModuleType,
    NotImplementedType,
    WrapperDescriptorType,
)
from weakref import WeakValueDictionary

import numpy as np

from .._checks import (
    check_count,
    check_finite,
    check_labels,
    check_pointwise,
    check_response,
    check_samples,
    is_boolean,
)
from ..core import _dyadic

__all__ = ["BlackBox", "FoldFit", "Model", "class_loss", "point_loss", "signed_labels"]


def signed_labels(y: np.ndarray) -> np.ndarray:
    """Map binary labels coded ``{0, 1}`` or ``{-1, 1}`` to ``{-1, 1}``."""
    y = np.asarray(y, dtype=float)
    values = set(np.unique(y))
    if values <= {-1.0, 1.0}:
        return y
    if values <= {0.0, 1.0}:
        return 2 * y - 1
    raise ValueError("binary labels must be coded {0, 1} or {-1, 1}")


def _is_zero_one(y) -> bool:
    y = np.asarray(y)
    return y.dtype.kind in "biuf" and bool(((y == 0) | (y == 1)).all())


def _class_codes(classes: np.ndarray, y: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Position of every label in the sorted ``classes``, and whether it is there at all."""
    codes = np.minimum(np.searchsorted(classes, y), len(classes) - 1)
    return codes, classes[codes] == y


def class_loss(kind: str, proba: np.ndarray, classes: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Loss of predicted class probabilities; the one definition used for every classifier.

    ``proba`` has shape ``(m, C)`` with columns in the order of ``classes``.
    With ``p`` the predicted probabilities and ``o`` the 0/1 indicator of the true class,

    * ``"squared"`` or ``"brier"`` is ``sum_c (p_c - o_c)^2 / 2``,
    * ``"absolute"`` is ``sum_c |p_c - o_c| / 2``,
    * ``"log_loss"`` is negative log probability, floored at float64 epsilon,
    * ``"zero_one"`` is ``1{most probable class != y}``, ties going to the smallest label.

    The three bounded scores lie in ``[0, 1]`` regardless of label coding. For two classes the
    first is ``(p - y)^2`` with ``p`` the probability of the positive class and ``y`` in
    ``{0, 1}``.  A hard prediction, all mass on one class, gives the misclassification indicator
    for the three bounded scores. An unseen label has predicted probability zero.
    """
    proba = check_finite("class probabilities", proba)
    classes, y = check_labels(classes), check_labels(y)
    if classes.ndim != 1 or not classes.size or y.ndim != 1:
        raise ValueError("classes and y must be vectors with at least one class")
    if proba.ndim != 2 or proba.shape != (len(y), len(classes)):
        raise ValueError(f"class probabilities must have shape ({len(y)}, {len(classes)})")
    if (np.any(proba < -1e-12) or np.any(proba > 1 + 1e-12)
            or np.any(abs(proba.sum(axis=1) - 1) > 1e-6)):
        raise ValueError("class probabilities must lie in [0, 1] and sum to one per row")
    # Keep bounded scores in range even at the accepted rounding tolerance.
    proba = np.clip(proba, 0., 1.)
    proba /= proba.sum(axis=1, keepdims=True)
    order = np.argsort(classes, kind="stable")
    classes, proba = classes[order], proba[:, order]
    codes, known = _class_codes(classes, y)
    if kind == "log_loss":
        truth = np.where(known, proba[np.arange(len(y)), codes], 0.)
        return -np.log(np.clip(truth, np.finfo(float).eps, 1.))
    if kind == "zero_one":
        return ((proba.argmax(axis=1) != codes) | ~known).astype(float)
    if kind not in ("squared", "brier", "absolute"):
        raise ValueError(f"unknown loss {kind!r} for a classifier")
    indicator = np.zeros((len(codes), len(classes)))
    indicator[np.flatnonzero(known), codes[known]] = 1.0
    gap = proba - indicator
    size = np.abs(gap) if kind == "absolute" else gap**2
    return (size.sum(axis=1) + ~known) / 2


def content_key(X: np.ndarray):
    """Key of an array by value, so that a cache cannot survive an in-place change.

    ``None``, never equal to a stored key, for arrays of Python objects.
    """
    X = np.asarray(X)
    if X.dtype.hasobject:
        return None
    digest = blake2b(np.ascontiguousarray(X).reshape(-1)).digest() if X.size else b""
    return X.shape, X.dtype.str, digest


def point_loss(kind: str, prediction: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Pointwise loss of a numeric prediction: ``squared``, ``absolute``, ``zero_one``, or
    ``brier`` for a predicted probability of the label 1 with ``y`` in ``{0, 1}``."""
    if kind == "zero_one":
        return (check_labels(prediction) != check_labels(y)).astype(float)
    prediction = check_finite("predictions", prediction)
    y = check_finite("targets", y)
    if kind == "brier":
        if not _is_zero_one(y):
            raise ValueError("the brier loss of a numeric prediction needs labels in {0, 1}")
        kind = "squared"
    if kind == "squared":
        return (prediction - y) ** 2
    if kind == "absolute":
        return np.abs(prediction - y)
    raise ValueError(f"unknown loss {kind!r}")


class FoldFit(ABC):
    """A fitted model that can evaluate losses and single-point deletions."""

    #: refits made inside ``delta`` for a hybrid policy or an optional diagnostic
    extra_fits: int = 0

    @abstractmethod
    def losses(self, X: np.ndarray, y: np.ndarray) -> np.ndarray:
        """Pointwise losses on ``(X, y)``."""

    def _loss_units(self, X, y):
        return _dyadic(check_pointwise(self.losses(X, y), len(y)))

    def _delta_block(self, X, y, cols):
        return self.delta(X, y, cols)

    def delta(self, X: np.ndarray, y: np.ndarray, cols: np.ndarray) -> np.ndarray:
        """``losses(X, y)`` minus the losses after deleting training row ``cols[j]``.

        Returns an array of shape ``(len(X), len(cols))``.
        """
        raise NotImplementedError("this model has no analytic deletion; use method='subsample'")


class Model(ABC):
    """A configured learner."""

    #: whether ``FoldFit.delta`` is available
    has_deletion: bool = True
    #: short description of how ``delta`` is obtained
    deletion_kind: str = "exact"
    #: solver runs behind one call of ``fit``; two for a paired difference
    fit_units: int = 1
    #: ``delta`` holds preprocessing learned from the training fold fixed
    frozen_preprocessing: bool = False
    #: whether the losses are those of :func:`class_loss`
    scores_classes: bool = False

    def _validate_response(self, y):
        check_response(y)

    def loss_scale(self, y: np.ndarray) -> str | None:
        """Name of the reported loss including its scale on ``y``; ``None`` if it is not known.

        Two learners measure the same risk when these names agree.  Squared error on scalar labels
        in ``{0, 1}`` is Brier-scaled. It is a bounded probability score only for predictions
        in [0, 1].
        """
        return self._scale_name(getattr(self, "loss", None), y)

    def _scale_name(self, kind, y):
        if callable(kind) or not isinstance(kind, str):
            return None
        y_arr = check_response(y)
        multi = y_arr.ndim > 1 and y_arr.shape[1] > 1
        indicator = self.scores_classes or (not multi and _is_zero_one(y_arr))
        if kind in ("squared", "brier"):
            return "brier" if indicator or kind == "brier" else "squared"
        if kind == "absolute":
            return "absolute_probability" if indicator else "absolute"
        return kind

    @property
    def loss_bounds(self) -> tuple[float, float] | None:
        """Range of the loss when it is known from its definition: ``(0, 1)`` for 0-1 loss."""
        loss = getattr(self, "loss", None)
        return (0.0, 1.0) if not callable(loss) and loss == "zero_one" else None

    def as_control(self) -> Model:
        """Variant whose deletion table is safe as a control variate: it never stops or refits."""
        return self

    def diagnostics(self, fits) -> dict:
        """Summary over the fold fits of how trustworthy the deletion formula was."""
        return {}

    @abstractmethod
    def fit(self, X: np.ndarray, y: np.ndarray, nominal_size: int | None = None) -> FoldFit:
        """Fit on ``(X, y)``.

        ``nominal_size`` fixes the sample size used in the normaliser and in the penalty.  It
        defaults to ``len(y)``; deletion refits pass the size of the undeleted training set.
        """


def _callback_input(values):
    """Private writable inputs, retaining integer indices and categorical labels."""
    values = np.asarray(values)
    return values.astype(float, copy=True) if values.dtype.kind == "f" else values.copy()


class _BlackBoxFit(FoldFit):
    boolean = False  # whether the loss function returned booleans, so that the loss is 0-1

    def __init__(self, predict: Callable, loss: Callable):
        self._predict, self._loss = predict, loss

    def losses(self, X, y):
        predicted = _callback_input(self._predict(_callback_input(X)))
        values = np.asarray(self._loss(predicted, _callback_input(y)))
        self.boolean = is_boolean(values)
        return check_pointwise(values, len(y)).copy()


def _classifier_fit(fitted, kind: str) -> _BlackBoxFit:
    if kind not in ("squared", "brier", "absolute", "zero_one", "log_loss"):
        raise ValueError(f"unknown loss {kind!r} for a classifier")
    if kind == "zero_one" or not hasattr(fitted, "predict_proba"):
        # Without probabilities, put all mass on the predicted label.
        if kind == "log_loss":
            return _BlackBoxFit(fitted.predict, lambda label, y:
                                -np.log(np.finfo(float).eps) * point_loss("zero_one", label, y))
        return _BlackBoxFit(fitted.predict, lambda label, y: point_loss("zero_one", label, y))
    classes = np.array(fitted.classes_, copy=True)
    return _BlackBoxFit(fitted.predict_proba, lambda p, y: class_loss(kind, p, classes, y))


# Weak references catch clone hooks that cache a fitted instance without keeping
# every deleted fit alive. Identity keys also work for unhashable estimators.
_live_clones = WeakValueDictionary()
# Some slotted estimators have no weak-reference slot. Bound retention even
# for a long sequence of deletion fits.
_recent_clones = OrderedDict()


def _registered(value):
    key = id(value)
    return _live_clones.get(key) is value or _recent_clones.get(key) is value


def _register(value):
    try:
        _live_clones[id(value)] = value
    except TypeError:
        _recent_clones[id(value)] = value
        if len(_recent_clones) > 64:
            _recent_clones.popitem(last=False)


_ENUM_INTERNALS = {"_value_", "_name_", "__objclass__", "_sort_order_", "_member_type_"}
_IMMUTABLE = (
    str, bytes, bool, int, float, complex, Decimal, Fraction, Pattern, type(np.mean),
    type, type(None), range, np.dtype, np.ufunc, FunctionType, MethodDescriptorType,
    WrapperDescriptorType, GetSetDescriptorType, MemberDescriptorType, EllipsisType,
    NotImplementedType,
)


def _is_torch_constant(value):
    torch = sys.modules.get("torch")
    names = ("dtype", "layout", "memory_format")
    return torch is not None and any(type(value) is getattr(torch, name, None) for name in names)


def _public_state(value, *, singleton=False):
    """Include inherited slots even when an instance also has a dictionary."""
    def included(name):
        if singleton:
            return name not in _ENUM_INTERNALS and not (
                name.startswith("__") and name.endswith("__")
            )
        return not name.startswith("_")

    for name, child in getattr(value, "__dict__", {}).items():
        if included(name):
            yield name, child
    for cls in type(value).__mro__:
        # The descriptors also cover single-string and exhausted iterable declarations.
        if "__slots__" not in vars(cls):
            continue
        for name, slot in vars(cls).items():
            if not included(name) or not isinstance(slot, MemberDescriptorType):
                continue
            try:
                child = slot.__get__(value)
            except AttributeError:  # uninitialized slot
                continue
            yield (cls, name), child


def _parameter_graph(root):
    """Snapshot edges before invoking a clone hook. Keep every incoming edge."""
    objects, edges, arrays = {}, {}, {}
    visited = set()

    def visit(value, singleton=False):
        key = id(value)
        mark = key, singleton
        if mark in visited:
            return
        visited.add(mark)
        named, members = {}, ()
        if isinstance(value, Enum):
            singleton = True
            named["value"] = value.value
        elif isinstance(value, MethodType | BuiltinFunctionType):
            owner = value.__self__
            if owner is not None and not isinstance(owner, ModuleType):
                named["owner"] = owner
        else:
            scalar = (isinstance(value, np.generic) and not isinstance(value, np.void)
                      and type(value) is value.dtype.type)
            if (type(value) in _IMMUTABLE or isinstance(value, type | np.dtype) or scalar
                    or _is_torch_constant(value)):
                if singleton and not isinstance(value, type) and getattr(value, "__dict__", None):
                    raise ValueError("clone would share mutable parameter state inside an Enum")
                return
            # A namedtuple may share its immutable shell. Its children still
            # participate in the mutable bijection on each incoming path.
            immutable = type(value) in (tuple, frozenset) or (
                isinstance(value, tuple) and hasattr(type(value), "_fields")
                and not hasattr(value, "__dict__")
            )
            if not immutable:
                if singleton:
                    raise ValueError("clone would share mutable parameter state inside an Enum")
                objects[key] = value
            if hasattr(value, "get_params"):
                named.update(value.get_params(deep=False))
            if isinstance(value, np.void | np.ndarray):
                arrays[key] = np.asarray(value)
                if isinstance(value, np.void):
                    for name in value.dtype.names or ():
                        if value.dtype[name].hasobject:
                            named[name] = value[name]
                elif value.dtype.hasobject:
                    named.update(enumerate(value.flat))
            elif isinstance(value, Mapping):
                # Match keys and their corresponding values as a single unordered edge.
                if all(type(k) in _IMMUTABLE for k in value):
                    named.update((("key", type(k), k), v) for k, v in value.items())
                else:
                    members = tuple(value.items())
            elif isinstance(value, Set):
                if all(type(k) in _IMMUTABLE for k in value):
                    named.update((("member", type(k), k), k) for k in value)
                else:
                    members = tuple(value)
            elif isinstance(value, Sequence) and not isinstance(value, str | bytes | bytearray):
                named.update(enumerate(value))
        for name, child in _public_state(value, singleton=singleton):
            # Conventional learned attributes do not belong to an unfitted clone.
            attr = name if isinstance(name, str) else name[1]
            if hasattr(value, "get_params") and (attr.endswith("_") or attr in named):
                continue
            named["attr", name] = child
        edges[key] = named, members
        for child in chain(named.values(), members):
            visit(child, singleton)

    visit(root)
    return objects, edges, arrays


def _check_topology(original, cloned, before, after, originals, copies):
    """Match both graphs in lockstep. Only active pairs can terminate a cycle."""
    forward, reverse = {}, {}
    changed = "clone changed the mutable parameter structure"

    def walk(a, b, active, groups):
        old, new = id(a), id(b)
        if type(a) is not type(b) or (old in originals) != (new in copies):
            raise ValueError(changed)
        if old in originals:
            if forward.setdefault(old, new) != new:
                raise ValueError("clone split a shared parameter; implement __sklearn_clone__")
            if reverse.setdefault(new, old) != old:
                raise ValueError("clone merged distinct mutable parameters")
        if (old, new) in active:
            return
        if isinstance(a, np.ndarray | np.void) and (a.shape != b.shape or a.dtype != b.dtype):
            raise ValueError(changed)
        if old not in before:
            if new in after or (a is not b and a != b and not (a != a and b != b)):
                raise ValueError(changed)
            return
        if new not in after:
            raise ValueError(changed)
        left, xs = before[old]
        right, ys = after[new]
        if left.keys() != right.keys() or len(xs) != len(ys):
            raise ValueError(changed)
        active = active | {(old, new)}
        for label, child in left.items():
            walk(child, right[label], active, groups)
        if xs:
            groups.append((xs, ys, active))

    def match(groups):
        # Resolve named ties first. For an unordered group, try each compatible
        # correspondence with rollback, including constraints from other groups.
        if not groups:
            return True
        xs, ys, active = groups[-1]
        saved = forward.copy(), reverse.copy()
        for i, candidate in enumerate(ys):
            pending = groups[:-1]
            if len(xs) > 1:
                pending.append((xs[1:], ys[:i] + ys[i+1:], active))
            try:
                walk(xs[0], candidate, active, pending)
            except ValueError:
                pass
            else:
                if match(pending):
                    return True
            for mapping, state in zip((forward, reverse), saved, strict=True):
                mapping.clear()
                mapping.update(state)
        return False

    groups = []
    walk(original, cloned, set(), groups)
    if not match(groups) or forward.keys() != originals.keys() or reverse.keys() != copies.keys():
        raise ValueError(changed)
    return forward


def _shared_storage(first, second):
    return any(np.shares_memory(a, b) for a in first.values() for b in second.values())


def _check_views(buffers, arrays, forward):
    """Overlapping views must stay tied, and separate arrays separate, within the clone."""
    def overlap(a, b):
        # Equal shapes and dtypes were checked already. The offset and strides
        # then determine which entries coincide.
        if not np.shares_memory(a, b):
            return None
        start = (x.__array_interface__["data"][0] for x in (a, b))
        return next(start) - next(start), a.strides, b.strides

    pairs = [(value, arrays[forward[key]]) for key, value in buffers.items()]
    for i, (a, x) in enumerate(pairs):
        for b, y in pairs[:i]:
            if overlap(a, b) != overlap(x, y):
                raise ValueError("clone changed which array parameters share storage; "
                                 "rebuild shared views in __sklearn_clone__")


def _clone_estimator(estimator):
    """Require independent storage and preserve mutable constructor aliases both ways."""
    from sklearn.base import clone

    originals, before, buffers = _parameter_graph(estimator)
    cloned = clone(estimator)
    if cloned is estimator or _registered(cloned):
        raise ValueError("estimator clone must return a fresh instance for each fit")
    copies, after, arrays = _parameter_graph(cloned)
    # A hook may also rebind parameters of the original. Fits must be independent
    # of its state on both sides of the call.
    current, _, storage = _parameter_graph(estimator)
    if copies.keys() & (originals.keys() | current.keys()):
        raise ValueError("clone reused a mutable parameter from the original or a previous fit")
    if _shared_storage(buffers, arrays) or _shared_storage(storage, arrays):
        raise ValueError("clone shares parameter storage with the original estimator")

    # A hook can also return fresh wrappers around a separate cached configuration.
    # Snapshot peers so weak references cannot disappear during traversal.
    if len(copies) > 1:
        for peer in list(chain(_live_clones.values(), _recent_clones.values())):
            live, _, storage = _parameter_graph(peer)
            if live.keys() & copies.keys() or _shared_storage(storage, arrays):
                raise ValueError("clone reused mutable parameters from a previous fit")

    forward = _check_topology(estimator, cloned, before, after, originals, copies)
    _check_views(buffers, arrays, forward)
    for value in copies.values():
        if callable(getattr(value, "fit", None)):
            if _registered(value):
                raise ValueError("clone reused an estimator from a previous fit")
            _register(value)
    return cloned


class BlackBox(Model):
    """Any learner given as a function, or as an estimator with ``fit`` and ``predict``.

    Parameters
    ----------
    learner
        BlackBox validates nominal_size but does not use it for training. The learner decides
        how to normalise its objective on the actual rows, including on deletion refits.
        Either ``learner(X_train, y_train) -> predict`` where ``predict(X)`` returns an array,
        or an object following the scikit-learn estimator interface.  The latter is cloned
        before every fit. A fixed integer ``random_state`` passes the same seed to each refit.
        With one fewer training row, mini-batch shuffles or bootstrap draws can still change.
        Estimators must support ``sklearn.base.clone`` and return independent, unfitted
        instances. Repeated mutable parameters in the public parameter tree must stay tied,
        and so must overlapping array views.
        Rebuild hidden ties and shared array views in ``__sklearn_clone__`` or a learner
        function. Functions are called directly on private training arrays and must return
        independent predictors. External closure state and loss callbacks are not cloned.
        Checks cover the full public parameter graph, including set members, cross-parameter
        references, shared NumPy storage and reuse of live estimator clones across fits.
        For clones without weak references the check covers the last 64 such clones.
        Hidden state and arbitrary storage aliases remain the caller's responsibility.
        Training, prediction and loss callbacks get private writable array buffers.
        Real floating inputs are passed in float64. Integer indices and categorical labels
        keep their dtype, so custom numeric callbacks must cast those before arithmetic.
    loss
        ``"squared"``, ``"absolute"``, ``"zero_one"``, ``"brier"``, classifier ``"log_loss"``
        or a function ``loss(prediction, y)`` returning one value per observation.  A function
        that returns booleans, such as ``prediction != y``, is a 0-1 loss with range ``(0, 1)``.

        For a scikit-learn classifier the named losses are those of :func:`class_loss`, computed
        from ``predict_proba``, or from the predicted label.
        ``"squared"`` and ``"brier"`` are then the same Brier score, equal in
        definition to that of :class:`BaggedEnsemble` and :class:`Logistic`.  A function
        receives the output of ``predict``.
    """

    has_deletion = False
    deletion_kind = "none"

    def __init__(self, learner, loss: str | Callable = "squared"):
        self.learner, self.loss = learner, loss
        if not callable(loss):
            if not isinstance(loss, str):
                raise ValueError("loss must be a name or a callable")
            if loss not in ("squared", "absolute", "zero_one", "brier") and not (
                loss == "log_loss" and self.scores_classes
            ):
                raise ValueError(f"unknown loss {loss!r} for this learner")

    @property
    def _is_estimator(self):
        learner = self.learner
        return hasattr(learner, "fit") and (hasattr(learner, "predict") or not callable(learner))

    @property
    def scores_classes(self):
        from sklearn.base import is_classifier

        if callable(self.loss) or not self._is_estimator or not isinstance(self.loss, str):
            return False
        if not hasattr(self.learner, "__sklearn_tags__"):
            # Plain cloneable estimators can use the legacy classifier marker.
            return getattr(self.learner, "_estimator_type", None) == "classifier"
        return is_classifier(self.learner)

    def _validate_response(self, y):
        # The named losses compare one prediction with one response. Only a custom
        # callback can reduce several outputs to one loss per observation.
        y = check_response(y, scalar=not callable(self.loss))
        if not callable(self.loss) and self.loss == "brier" and not self.scores_classes:
            if not _is_zero_one(y):
                raise ValueError("the brier loss of a numeric prediction needs labels in {0, 1}")

    def fit(self, X, y, nominal_size=None):
        check_samples(X, y)
        self._validate_response(y)
        if nominal_size is not None:
            check_count("nominal_size", nominal_size)
        X, y = _callback_input(X), _callback_input(check_response(y))
        if self._is_estimator:
            fitted = _clone_estimator(self.learner).fit(X, y)
            if self.scores_classes:
                return _classifier_fit(fitted, self.loss)
            predict = fitted.predict
        else:
            predict = self.learner(X, y)
        if not callable(predict):
            raise TypeError("learner(X, y) must return a callable predictor")
        loss = self.loss
        if not callable(loss) and isinstance(loss, str):
            kind = loss

            def loss(prediction, target):
                return point_loss(kind, prediction, target)

        return _BlackBoxFit(predict, loss)
