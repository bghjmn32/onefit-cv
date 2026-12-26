# Numerical contracts

How values are computed and rounded, and what happens at the edges of floating point. The
statistical statements are in [MATHEMATICAL_GUARANTEES.md](MATHEMATICAL_GUARANTEES.md).

## Sums, centring and the trace

Refits form full-minus-deleted loss differences in exact binary units. Fold centring,
reciprocal products and subsampling weights use integer or rational arithmetic.
The identity C = sum(q)/n holds before rounding. Use `result.C` directly because the
entries of `result.q` are rounded independently. Expected-risk and selection calculations
combine losses with unrounded deletion column totals before centring. Paired inference
uses both loss vectors before rounding their difference, including for the influence
values used to estimate degrees of freedom.

## Certificates at small variance

Standalone `ZeroBridge` checks the supplied sample mean or each observed loss against
the known range, allowing a rounding tolerance of 10⁻⁹ times its width.
For bounded losses the certificate uses within-fold variance in units of the loss
range. It also applies when the original variance underflows or is subnormal, since
the trace products can then lose precision. Grid selection intervals use normal
approximations and warn when the winner meets the rarity threshold. The single-model
certificate does not account for selection.

## Learners

Ridge and kernel ridge carry binary exponents through the solve and deletion gain.
The public `inverse` is a float64 snapshot and can overflow even when the scaled
displacement is representable. Logistic deletion takes a Newton step from the returned
fit using the full gradient of the deleted objective, including any residual gradient.
Nearest neighbours resolve extreme distances and close rankings using integer squared
distances. Training order breaks genuine ties.

`Ridge` and `Logistic` stop with an error when a training point has leverage one to rounding error,
because its deletion cannot be computed from the fit.

### Elastic net and lasso

For the elastic net and lasso, the support certificate checks positive curvature after
deletion, unchanged signs of active coefficients and strict slack in the optimality
conditions for inactive features. Nearly interchangeable columns can let a numerical
solver stop on a different support even when the optimum is unique. The check therefore
allows for rounding, the dual-gap tolerance `tol`, and the accepted gradient residual
bounded by `kkt_tol` and a data-dependent ceiling. It accounts for the amplification of
coefficient errors by low curvature. A certified update and a cold solve meeting those
bounds use the same active equations after polishing, up to floating-point error.

The default `"strict"` policy uses the formula even for uncertified points, where it is
an approximation. `ElasticNet(deletion_policy="hybrid")` refits every uncertified point
from zero. `"hybrid_leverage"` does so only for high-leverage or singular deletions.
Both count refits in `n_extra_fits`. With `leverage=False` nothing is certified exact:
`support_lock_rate` is 0 and the share with an unchanged active set is reported separately as
`approx_active_set_rate`.

### Networks

`TrajectoryNet` retains O(L × width × d) numbers per fold for L training rows and d features.
The curvature calculation also uses O(L² × width) temporary storage. When `tau * steps` is
large, compare with `method="refit"` or set `TrajectoryNet(check_refits=2)` in analytic mode.
This checks the two largest deletion columns by Euclidean norm per fold and adds 2K fits.
`result.info["linearization_checks"]` reports each fold's correlation and slope against
refits. A correlation below 0.6 or a slope outside [0.7, 2.0] triggers a warning.
The default `check_refits=0` keeps the extra fit count at zero.

## PyTorch probe

Gradients and curvature use the training dtype. Live derivative readings are centred
into float64 tensors. Refits subtract the original loss values in exact binary units
before centring. Live pairs and paired records use both loss vectors for the mean and
within-fold variance. Single-procedure means use a float64 tensor reduction.
Sampled products accumulate exactly from the available readings. Reporting extremely
large or small squared units can require extended `numpy.longdouble`. Nonfinite trace
estimates trigger the configured fallback. An unrepresentable sampling error is infinite.
Both the core and the probe scale variance components before forming standard errors.
When the components fit but their sum exceeds the host range, the reported sum can
be infinite while the standard error and interval remain finite.
The probe uses a normal interval. At zero variance it reports a zero-width interval with
a warning. `interval(loss_bounds=(lo, hi))` returns the certificate of `ZeroBridge` in that case and
for rare losses, as the core library does. The Satterthwaite procedure applies to the core only.

Two heuristic concentration diagnostics indicate when a few held-out losses dominate.
`ProbeResult.effective_errors` is `n / skewness²` and `ProbeResult.effective_tails`
is `n / max(excess_kurtosis, eps)`. Both denominators have a floor of `eps = 1e-300`.
Constant losses give zero for both. Small values warn that the variance estimate may
be unreliable. The interval calculation still uses the original sample size.

## Reference methods

The fold, repeated-split, half-sample and resampled-correlation calculations keep
binary loss totals and mean contrasts exact through the variance reductions.

## Cost of exact sums

Two folds are processed at a time, each with a table of b² loss changes for b rows per fold. Tables of
doubles with b of at least 128 take a fast path. Learners that return exact differences, such as `Logistic`,
`NearestNeighbors`, networks, forests, refits and paired comparisons, use arrays of Python integers instead. The result is
exact either way, and the number of model fits is unaffected.

One run on one thread, two folds and five features; memory is the increase of the peak over the start:

| Learner | b = 500 | b = 1,000 |
|---|--:|--:|
| `Ridge` | 0.2 s, 24 MB | 1.4 s, 92 MB |
| `NearestNeighbors(3)` | 0.2 s, 44 MB | 0.9 s, 173 MB |
| `Logistic` | 0.5 s, 142 MB | 2.2 s, 562 MB |

Memory grows with b², so ten times as many rows per fold need about a hundred times as much. With several
worker processes, each needs this amount; lower `--jobs` if memory is short.

## Platforms without extended precision

Results in extended precision need a NumPy `longdouble` that is wider than a double. Without it, only the range
of a double is available. `CVTRACE_SIMULATE_BINARY64=1` makes the test suite run as on such a platform. This is a
simulation and no substitute for a run on that platform.
