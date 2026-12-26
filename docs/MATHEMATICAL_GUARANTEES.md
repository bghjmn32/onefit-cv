# Mathematical guarantees

What is estimated, which statement each function implements, and the conditions under which it
holds. Floating-point behaviour is in [NUMERICAL_CONTRACTS.md](NUMERICAL_CONTRACTS.md), the
interface in [API_REFERENCE.md](API_REFERENCE.md).

The usual standard error of a cross-validation estimate treats the losses of different folds as
independent. They are not: a test point in one fold is a training point for all the others.
`cvtrace` estimates the missing cross-fold term from the K models that cross-validation has
already fitted. For ridge regression, the elastic net and lasso, penalised logistic regression,
nearest neighbours, small two-layer networks and bootstrap ensembles with supported losses,
this needs **no extra model fits** by default. Other learners and losses use deletion refits,
which are counted separately.

## The variance and its three parts

Let n = Kb and L = (K−1)b. For a test point i and a training point j of its model, Δ_ij is the loss
at i minus the loss at i after deleting j from the training set, with the penalty and the
normalisation kept at their size-L values for native penalised models. `BlackBox` checks that an explicit
`nominal_size` is a positive integer. The wrapped learner determines its own normalisation on the
remaining rows. A fixed integer `random_state` passes the same seed to each refit. With one
fewer training row, mini-batch shuffles and bootstrap draws can still change.
Conditional unbiasedness under subsampling requires fixed deletion and control
tables. Fix learner randomness across evaluations, or the target may also average over that
randomness. With P_b the unbiased centring within folds
(factor b/(b−1)),

- **D** = pooled within-fold sample variance of the losses,
- **C** = (1/n) tr((P_b Δ)²), the cross-fold trace,
- **V** = min{max(D + C, τ_n), (1 + μ_{K,b}) D}, where

  μ_{K,b} = (K−1) · binom((K−2)b, K−2) / binom((K−1)b−1, K−2).

For example μ_{5,12} = 1904/1081, and μ_{5,b} → 27/16 as b grows. The interval is the
cross-validation estimate ± t · sqrt(V/n), with Satterthwaite degrees of freedom computed from the
estimated influence of each point. `interval(link="log")` requires nonnegative losses and
`interval(link="logit")` requires every loss to lie in [0, 1]. Use the default identity link
for signed differences. With a positive estimate, the log interval exponentiates each
endpoint after adding or subtracting the relative half-width in log coordinates. Extreme
endpoints can round to zero or infinity. `interval_report()` returns the same interval with its
provenance: the untruncated and the used variance, whether truncation was active, and the branch.

## Truncation

**Truncation.** Write V\* = n·Var(estimate − average fitted risk) over samples and
C\* = V\* − E[D]. The sharp bound V\* ≤ (1 + μ_{K,b}) E[D] assumes a fold-blind learner
that uses the same rule and seed across folds and treats training rows symmetrically
(training-permutation invariance). Without symmetry the general bound is V\* ≤ K E[D],
and C\*/E[D] can reach K−1. The core clipping rules and `table_only_worst_case_mu` use
the sharper cap with D plugged in, without checking these assumptions. Sample estimates
can lie outside that range, even with D = 0 and C = 8.

The default floor τ_n is D/√n for analytic and exhaustive deletions. For `method="subsample"`
it is D, so noise in a negative C cannot shorten the interval below the within-fold width.
This can widen the interval when the true cross-fold term is negative. With at least two
deletions per fold, `result.info["C_subsample_se"]` estimates the sampling error in C by
jackknifing the selected rows within each fold. It is zero for exhaustive refits.
`clip="proved"` uses [0, (1 + μ)D] and `clip=False` returns D + C unchanged.

## Rare losses

**Rare losses.** If no error is observed, if every row is an error, or if n·D ≤ a_n·B² for a loss with
range B, where a_n = (log log(eᵉ + n))², the variance estimate is not usable and a normal interval could
have width zero. With a known loss range the interval then comes from `ZeroBridge`, a finite-sample
certificate that combines the zero-event bound, an exponential-moment bound and the empirical Bernstein
inequality. The range is known for 0–1 loss, which includes loss functions that return booleans. It can
be given as `interval(loss_bounds=(lo, hi))` for others, to `echo_bar(..., loss_bounds=(lo, hi))`, and to
`paired_cv_test(..., loss_bounds=(-1, 1))` for loss differences. Without a known loss range,
zero pooled within-fold variance (`D == 0`) gives the undetermined interval `(-inf, inf)`.
This includes losses that are constant within each fold even when the fold means differ.

**Both ends.** All rows right and all rows wrong both give D = 0, and get mirrored intervals. For a loss in
[lo, hi] with b rows per fold and u = log(4/α_n)/b, α_n = (1 − level)/max(a_n, 1), they are

- [lo, lo + (hi − lo)·u] if every held-out loss is lo,
- [hi − (hi − lo)·u, hi] if every held-out loss is hi.

For n = 200 and K = 5 this is [0, 0.136] and [0.864, 1] at level 95%. The second line is the first one applied
to the loss lo + hi − ℓ. The bound counts the b rows of one fold and not all n: the folds are dependent, and
a binomial limit for n independent rows would be too narrow. In folds of a few rows, where u exceeds 0.8, the
other two bounds can shorten the interval a little further. That all observed losses are 0.0 or 1.0 is no
declaration of a range: the squared error of the prediction 0 is 1 for every label −1 or 1.

The certificate on its own misses with at most its stated probability for every n, over the
randomness of the whole sample; it is not a statement given the training folds, which together are
the whole sample. The rule that switches between the certificate and the studentised interval has
asymptotic coverage only. `interval_report().guarantee` names the kind of statement.

```python
errors = cv.cv_trace(cv.NearestNeighbors(3, "zero_one"), 5 * X, np.ones(200))
print(errors.estimate, errors.interval(), errors.interval_report().branch)   # no error in 200
```

## Targets

Three targets are distinguished:

| Target | Function |
|---|---|
| Average risk of the K fitted models | `CVTraceResult.interval` |
| Expected risk μ_L over training sets, fixed dimension | `CVTraceResult.expected_risk_variance` |
| Expected risk μ_L, ridge with d proportional to n | `fixed_risk_variance` |

## Held-out evaluation

**Held-out evaluation.** Often the first target is itself measured on m independent new cases that all K
models share. Given the models, the noise of that measurement is Var(ℓ̄(Z))/m with
ℓ̄(Z) = (1/K) Σ_k ℓ(f_k, Z), the loss averaged over the fold models. By Jensen's inequality
Var(ℓ̄) ≤ (1/K) Σ_k Var(ℓ(f_k, Z)), and D estimates the expected value of the right side. So

- `interval(finite_holdout=m)` uses V + D·n/m, a conservative approximation and not an identity;
- `interval(holdout_losses=E)`, with E the K×m table of held-out losses, uses the unbiased estimate
  V + (n/m)·Var_m(mean_k E[k, ·]).

The report separates `cv_variance` and `evaluation_variance`. Their sum determines the studentised
interval. Constant held-out losses give zero empirical evaluation variance. The `ZeroBridge`
certificate still accounts for sampling m independent cases, since their population variance
can be positive. When the sample is drawn without replacement from N cases, the variance around
μ_L shrinks by 1 − n/N (`expected_risk_variance(population=N)`).

## Expected risk

**Expected risk needs a fixed feature space.** `Standardized` learns means and scales in every
training fold, and its deletion formula holds them fixed. For the variance around μ_L the omitted
effect is of first order: with x = ±1, y = 1 + x and ridge with λ = 1 the correct limit is 4 and the
formula would give 1/4. `expected_risk_variance` therefore raises a `ValueError` for analytic results
of `Standardized` models. Use `method="refit"`, which recomputes the standardisation after every
deletion, or standardise once with statistics that do not depend on the sample.

The same omitted effect changes the covariance of score gaps in selection. If any candidate
freezes preprocessing, `select_winner` reports the winner but leaves its locks and truncation
limits unavailable. Use `kind="simultaneous"` for a Bonferroni band, or recompute deletions
with `method="refit"` for joint and truncated intervals. Flag manual tables that freeze learned
transforms with `frozen_preprocessing=True`. The grid benchmark refits all fold-standardised
candidates. Every winner-dependent row counts all G×K base fits. Trace and selection rows
also count the G×n×(K−1) deletion refits when preprocessing is learned inside folds.

`fixed_risk_variance(X, y, folds, lam, fits=result.fits)` reuses the fold fits of
`cv_trace(..., keep_fits=True)`. With more features than observations it works with L×L matrices only.
It warns when the fits were standardised inside the folds, because it has the same gap.

## From theorems to functions

Analytical results implemented across the single-model and paired modules:

| Result | Statement implemented | Function |
|---|---|---|
| Variance decomposition | V = D + C from K fits; studentised interval | `cv_trace(method="analytic")`, `core.cross_fold_trace` |
| Symmetric overlap ceiling | V\* ≤ (1 + μ_{K,b}) E[D] for fold-blind, permutation-invariant training with a shared rule and seed | `mu_bound`, `mu_limit`, `clip_variance` |
| Bounded-loss zero-variance bridge | Unconditional finite-sample certificate for rare and constant bounded losses | `ZeroBridge` |
| Subsampled deletion trace | Unbiased estimate of C from m deletions per fold, with control variate | `cv_trace(method="subsample")`, `models.subsample_trace` |
| Proportional-dimension ridge | Ridge, squared error, d proportional to n | `Ridge` |
| Penalised classification | L2-penalised classification: Brier, log and 0–1 loss | `Logistic` |
| Locked-support lasso and elastic net | Elastic net and lasso with a locked active set | `ElasticNet`, `Lasso`, `ElasticNetFit.support_locked` |
| Nearest neighbours | k nearest neighbours, classification and regression | `NearestNeighbors` |
| Out-of-bag ensembles | Forests and bagging, out-of-bag deletion | `BaggedEnsemble` |
| Common-fold paired difference | Difference of two learners on common folds | `paired_cv_test`, `LossDifference` |
| Post-selection grid interval | Interval after grid selection: truncation limits, near ties | `select_winner`, `GridSelection.interval` |
| Fixed-dimension expected risk | Expected risk in fixed dimension, smooth learners | `CVTraceResult.expected_risk_variance` |
| Proportional-dimension ridge expected risk | Expected risk for ridge in proportional dimension | `fixed_risk_variance` |
| Single-step two-layer network | Two-layer network after one joint gradient step | `OneStepNet`, `models.one_step_trace` |

The results hold under the conditions stated on this page. These parts of the package go beyond
them: `TrajectoryNet` (several gradient steps) linearises the training path; the Satterthwaite
degrees of freedom and the lower truncation τ_n are package conventions.
`Standardized` holds the fold's means and scales fixed when a point is deleted.
With `row_norm=True`, it rescales free features to give the whole row norm √d when
the free-feature norm exceeds `1e-8`. The denominator has a floor of `1e-8`.
Zero free features stay zero and all-passthrough rows stay unchanged.
`models.one_step_trace` is a closed form for independent standard normal features only; `OneStepNet`
has an algebraically exact deletion formula for any features. It sums cached first-step
updates in exact binary units, removing each row before rounding the surviving weights.
For `zero_one`, clear margins use rank-one subtraction. Ambiguous hidden inputs or scores
are reevaluated with the surviving weights. Near-subnormal weights, updates or query
features also trigger reconstruction. A positive margin still counts
as correct, however small. This uses cached gradients and adds no solver fits.

## Learners and their deletion formulas

| Learner | Deletion formula |
|---|---|
| `Ridge`, `NearestNeighbors`, `OneStepNet` | exact |
| `KernelRidge(kernel, lam=0.5)` | exact dual deletion for a fixed positive semidefinite callable `kernel(X1, X2)` returning a pairwise Gram block |
| `ElasticNet`, `Lasso` | exact for the unique mathematical optimum on certified deletions with leverage correction. The certified share is `result.info["support_lock_rate"]` |
| `Logistic` | one Newton step |
| `TrajectoryNet` | first-order recursion along the training path, removing the deleted point from the curvature |
| `BaggedEnsemble` | average over the trees that omit the point; use a few hundred trees. A point that no tree omits raises an error, or is counted in `oob_missing_count` with `oob_missing="mean"` |
| anything else | actual refits, `K(K−1)m` extra fits |

For uniform bootstrap draws of fixed size and fixed training settings, averaging trees that
omit a point estimates the infinite-forest predictor on the remaining cases at that draw size.
A literal finite refit can differ in tree count, draw size, weights and realised randomness.

Subsampling with the out-of-bag table as control variate is unbiased for any number of trees, but the
control helps only if it tracks the refits. With very few trees it can add noise: on simulated data
with n = 60 and 5 trees it raised the standard deviation of the estimate of C two- to threefold. Pass
`control_variate=False` to `models.subsample_trace` in that case.

## Which risk an interval is about

Cross-validation trains K models, and a model trained on all n rows is often the one put to use.
Three risks therefore appear in practice, and one interval does not cover all of them equally well.

| Risk | Meaning | Use |
|---|---|---|
| R̄ = (1/K) Σ_k R(f_k) | average risk of the K fitted models of this run | `result.interval()` |
| R(f_n) | risk of the model refitted on all n rows with the same recipe | same interval, under the conditions below |
| μ_L = E R(f_k) | risk averaged over training sets of size L | `result.expected_risk_variance()`, `fixed_risk_variance` |

The interval for R̄ is centred at an estimate built from models trained on L = n − n/K rows. The
model trained on n rows is usually a little better, so its risk tends to lie towards the lower end.
In the 96-cell suite (`reproduce/suite_96cells_and_probes.py`) the unadjusted interval covered R(f_n) in
93.1% and R̄ in 93.4% of runs. In 6 of the 96 cells it covered R(f_n) at least two points less often
than R̄, with 82.6% in the worst cell. All six have r/n ≥ 0.3, where r is the trace of the hat matrix.
Two checks are recommended before the interval is quoted for R(f_n). Both thresholds are empirical and
were chosen on the same cells; they are not theorems.

- The refit takes the same number of optimisation steps as the fold models. The same number of
  epochs on more rows means more steps, and the interval can then miss the refitted model.
- r/n ≤ 0.3, or √n · (R̂ − training loss) / (2(K−1)√V̂) ≤ 0.41. Otherwise use ten folds, which
  halves the gap between L and n.

## The reading from a second random split

`swap_bar` compares models trained on different random splits. Let ϱ(c) be the correlation, on one new row, of the
losses of two models that were trained with the same seed on L rows each, c of them shared; every loss is taken minus the
risk of its model. For a learner whose result does not depend on the order of its training rows, ϱ is convex and
nondecreasing with ϱ(L) = 1 (without randomness), and the covariance between two folds that share m = (K − 2)b
training rows satisfies

  C\* ≤ L · {ϱ(m + 1) − ϱ(m)} · E[D].

Let e_i and e'_i be the losses of row i under two models that were both trained without it, and v half the variance of
e_i − e'_i over the rows held out by both, or half the square if there is a single one. Then E[v] ≥ {1 − ϱ(c)} E[D], with
equality for two rows or more and one seed. Because ϱ is convex, v / (L − c) is on average not below the slope of ϱ at c
and at every smaller overlap, times E[D].

**Repeated cross-validation.** Take all pairs of folds from different rounds. Let a be the number of rows a pair has in
common, Σ the sum over the pairs with 1 ≤ a < b, and N₀ the mean number of pairs without a common row per two rounds.
With

  S = L · Σ a v / Σ a (b − a),  X = 2 · Σ (b − 2a) v / {R (R − 1) n} + N₀ S / {K (K − 1)},

- n · E(score of one round − average risk of its K models)² ≤ E[D + S];
- n · E(mean score of R rounds − average risk of all K·R models)² ≤ E[D + S/R + (1 − 1/R) X].

If all pairs have a = b/K rows in common, X = (1 − 2/K) S, and the second line is D + S {1 − (2/K)(1 − 1/R)}. That short
form must not be used for uneven pairs. It can be too small, by a fraction of the order 1/b.

**Any other splits.** Let model t be tested on the set E_t, and let every row it tests have the weight w_t in the score.
Write p for the number of rows that two models t ≠ u both test, c for the training rows they share, A = w_t w_u p, and
B = w_t w_u · #{rows of E_t that train u} · #{rows of E_u that train t}. The variance of the score is on average at most

  D · Σ w_t² |E_t| + Σ_{t≠u} {A (D − v) + B v / (L − c)}.

A pair without a common test row takes the average reading Σ p v / Σ p (L − c) of the pairs that share as many training
rows or more. If there are none, it takes the largest slope that any learner can have. If p = 1 and B < A (L − c), the
term − A v is left out. For training sets of different sizes L is the smaller one, and D is weighted accordingly.

These statements hold for every sample size and need no stability condition. They need independent rows, splits that are
drawn without looking at the data, a loss that depends on the model and its row only, and a learner that does not depend on
the order of its training rows, or that shuffles or resamples them anew in every fit. The seeds may be the same or
independent. If all fits shuffle with one and the same seed, the equations below can fail, though no case is known in which
the interval becomes too short. The bounds are on the average: S varies from one split to the next. They are the method
`"bound"` of `swap_bar`, and `safe_half` in every result. If the learner is stable in the sense of the coverage theorem, the
interval covers the average risk of the models with at least the nominal probability in the limit.

### As many rounds as folds

One round never tests a row with two models, and this hides the covariance between folds. Two rounds show it. Put the
changes d_i = e_i − e'_i of the losses into a K × K table, by the fold of the row in the one round and in the other. Let cell
C have a_C rows and the sample variance s_C² of d, and leave out cells with a single row. Let SS be the interaction sum of
squares of the two-way analysis of variance, and h_C the leverage of a row of C in it. Then

  T = ½ Σ_C a_C h_C s_C² − ½ SS  has the mean  Σ_C a_C² h_C γ_C,

where γ_C is the covariance of the losses of two rows that train each other's models. Neither the noise of the losses nor
the risks of the models enter. Let t_C be the number of pairs of rows, one from each of the two folds of C, that train each
other's models. With the averages over all pairs of rounds

  M = mean of T Σ t_C / (n Σ a_C² h_C),  G = mean of ½ Σ a_C s_C² / Σ a_C,

the method `"read"` uses D + S/R + (1 − 1/R) {max(M, 0) − G} as n times the variance of the score.

- If all cells have the same number a ≥ 2 of rows, M is (K − 1)² times the difference of half the two mean squares, and
  the expression without the truncation is on average n · E(mean score − average risk)² + (K E[G] − C\*)/R, where C\* is
  the covariance between the folds of one round. This is not below the first term, for every n and every R ≥ 2. The
  truncation only adds to it.
- For folds of one size drawn at random, whose cells differ in size, it can be too small by a share of the order 1/n, with
  separate seeds n^(−1/2).
- Under the conditions of the coverage theorem the interval covers the average risk with at least the nominal probability,
  up to terms of the orders n^(−1/2) and 1/R², with separate seeds 1/R. More rows do not remove the terms in R. For learners
  with one seed, and as many rounds as folds, a numerical search found no limit of the coverage below 94.6% for a 95%
  interval.
- If M is not negative on average, the length is at most 1 + O(1/R + n^(−1/4)) times the ideal one, with separate seeds
  1 + O(R^(−1/2) + n^(−1/4)).

**What Lean checks here.** The sub-library `lean/DoubleDifference/` proves the first item for one training rule that
does not depend on the order of its rows once its own randomness is averaged out: the expression is on average
n · E(mean score − average risk)² + (K E[G] − C\*)/R with 0 ≤ (K E[G] − C\*)/R ≤ 2K E[G]/R, also with M truncated at
zero, for one common seed (`Headline.two_way_tables_read_variance`) and for separate seeds when the expectation includes
them (`Headline.two_way_tables_own_seeds`). For K ≥ 3 folds of one size, fixed before the rows are seen, whose cells
differ in size but all have two rows or more, it proves the same kind of statement for a different estimate, in which the
weights of the cells depend on the sizes of all cells (`Headline.any_folds_read_their_variance`). The leverage-weighted
reading above, which `swap_bar` uses when the cells differ in size, is a paper proof, and its mean can be short by a
term of order 1/n, as the second item says. The identity behind both, a function of the losses on two or more common
test rows whose mean is the covariance of the errors of two models, is `Headline.double_difference`; its extension to
weighted sums of many models is `Headline.variance_of_shared_tests`. Coverage and length are not formalized.

The standard error of M is about 2 (K − 1) H / √{R (R − 1)}, with H half the mean square of the interaction. It is below 2H
if R ≥ K, and `method="auto"` reads M only then. The rule looks at the splits and not at the losses. To choose the shorter
of the two intervals after the fact would not be safe on average.

**Folds with equal shares of every class** depend on the labels. Both methods may ignore the classes if every cell has two
rows or more and the same number of rows of a class as every other cell, and if one training row moves the risk within a
class by O(1/n). The average is then too small by at most a term of the order n^(−1/2). If the rows of every class are dealt
to the folds at random, the reading can lose a further term of the order 1/b, and so can the bound, as far as it has been
computed.

**Random splits** are read with two rows at a time. The mean of every row over the splits that test it is taken from its
losses. The products of two rows, over the splits that test both of them, then show their covariance, after the part that
one model gives to all its test rows is taken out. For splits of which every two test the same number of common rows this is
exact on average. Here no term such as (K E[G] − C\*)/R is left to absorb the noise of the reading, so the interval uses a
quantile of Student's t with 2 (variance / standard error)² degrees of freedom. `"auto"` asks for at least (n / b)² splits
if the test sets have b rows. For folds and splits alike, two test sets must share a row or more on average, b² ≥ n.

### Runs that differ only in the seed

Let every fit have a seed of its own, independent of the rows and of the other seeds. Write J for the loss of a row
minus the risk of the model, J̄ for its mean over the seed, D_s = E J̄², and W = D − D_s for the variance of a loss
over seeds. Two fits never share a seed, so every product of two of them has the mean that it has for J̄. In the
covariance between folds and between rounds the seeds do not appear, only in the squares of the single losses.

Run the cross-validation T times on R different partitions, T/R times on each, and average the losses of every row over
the runs with the same folds. Let D, G and M be computed from the table of averages. Then n · E(mean score − average
risk of all T·K models)² is at most

- R = 1: E[D + μ (D − W/T)], with μ = μ_{K,b};
- R ≥ 2, reading: E[D + (K/R)(G − (R/T) W) + (1 − 1/R)(M − G)];
- R ≥ 2, bound: E[D + (K − 1 + 1/R)(G − (R/T) W) − (1 − 1/R) G].

W is read without bias as half the variance, within a fold, of the difference of the losses of two fits that differ
only in the seed. These can be runs of the table, or one fold trained once more. The statements hold for every n, K, R
and T, for folds with cells of one size, and need no stability. They need a training procedure that treats its rows
alike after averaging over the seed, so shuffling, random batches, augmentation and random rows for early stopping are
allowed. Truncating a difference at zero only adds to the bound. For random folds, whose cells differ in size, the same
terms of the order 1/n as above remain for the reading.

- **If seeds are shared, W must not be subtracted.** If all folds of a run have one seed, the covariance between the
  folds contains a part of W. In small examples the variance with the subtraction is then as low as a third of the
  truth for the least favourable learner. The same holds if fold k has the same seed in every run, and if the extra fit
  also changes something that all other fits share, such as the starting weights. The averages alone, without the
  subtraction, are safe in all these cases if the learner treats its rows alike for every value of the seed, and so are
  the two bounds if it puts them in a random order.
- **Coverage.** The interval covers with at least the nominal probability in the limit even if no single fit is stable,
  provided the average over the seed satisfies the conditions of the coverage theorem, and the variance of a loss given
  the model, and the covariance of the losses of two seeds, converge. The second condition cannot be dropped. With the
  reading a term of the order 1/R² remains, as above.
- W is subtracted if it was measured on at least 8κ² rows, with κ = μ for one partition, K/R for the reading and
  (K − 1)R + 1 for the bound. Then its noise adds little to the length. The rule depends on the design only. The number
  8 is not a theorem. It was chosen with simulations.

### What more rounds change

Let V(r) be n times the mean squared error of the mean score of r rounds around the average risk of their models. For
rounds with random partitions that are independent of each other V(r) = V(∞) + {V(1) − V(∞)}/r, for every n. The same
line describes, on average, the square of the length that the function will report after r ≥ K rounds, with D + S at
r = 1 and D − G + M in the limit. `more_rounds` computes both ends from the rounds at hand, with M cut to the range
from 0 to (K − 1) G. Its noise is that of M: useful to see whether more rounds can matter at all, not to compare small
differences.

### A shorter bound

The method `"curve"` is not the default. A learner is a mixture of learners of a single order r = 0, 1, 2, …, for which ϱ(c) is
c(c − 1)⋯(c − r + 1) divided by L(L − 1)⋯(L − r + 1). Each order gives one point: the likeness that v would show, and the
variance that the score would have. The least concave curve above these points is the largest variance for a measured
likeness. The method reads it off, and stays at the top of the curve for every likeness below, because models with
different seeds agree less than their training rows alone would let them. For one round the top is μ_{K,b}. The curve is
never above the straight line of the bound for even folds; otherwise the smaller of the two is used. For one round and
one new fold that takes equally many rows from every other, `cvtrace.swap.swap_envelope` is this curve, and
`method="envelope"` gives the same interval as `"curve"`.

For one round and one new fold that takes equally many rows from every other, with one seed for all models, the coverage
theorem holds here as well. In finite samples there is no guarantee. The curve is concave, so the noise of the measured
likeness makes it too low on average. In simulations of two linear regressions that differ in one useless feature the
average variance was 0.74 to 0.94 times the true one, and the interval covered 89.5% to 96.8%. In the same settings the
bound covered 97.6% to 98.7%.

`tests/test_swap_bar.py` checks the statements on averages by complete enumeration of all data sets: the bound for five
rows, for even and uneven folds, a single new fold and other splits, and the reading for two and three rounds of two
folds and for seven splits. `tests/test_seeds.py` does the same over all data sets and all seeds.
`reproduce/interface_coverage.py` measures the coverage.

## Readings that need only the K fits and no deletion

These closed forms are not functions of the package. The examples and `reproduce/` compute them in a
few lines. They are large-sample formulas and not finite-sample bounds.

**One number for ridge.** For squared error, write the prediction for test row i as Σ_j h_ij y_j over
the training rows, v_i = Σ_j h_ij², v̄ the average of v_i, and u = v̄ / (K − 1 + v̄). The term that the
within-fold variance misses is then approximately

  C ≈ 4 (K−1) R̂² u (1−u)²,

so D + 4(K−1)R̂²u(1−u)² replaces D. It is the noise-dominated limit for rows of comparable leverage. It uses
no labels beyond the loss average R̂. When a few rows carry very high leverage, it can be too small and
the full trace is preferable. Example: `examples/01_ridge_one_number.py`.

**No signal.** Suppose the labels are balanced and independent of the features, the folds are
stratified, and the learner has many effective features and is close to linear in the labels. The
conventional standard error of the cross-validated score is then too small by a constant factor.

| Score | Factor for the standard error | Limiting level of a one-sided nominal 5% test |
|---|---|---|
| Accuracy | √(1 + 2/π) ≈ 1.279 | 9.9% |
| AUC, computed in each fold and averaged | √(1 + 3/π) ≈ 1.398 | 12.0% |
| Loss that is linear in the score near zero | √2 ≈ 1.414 | 12.2% |

For learners f = Hy that are linear in the labels, the factor can also be computed from the features
and the folds alone. That version follows small samples, few effective features and small penalties
better than the constant. Nearest neighbours and nearly untrained networks have smaller factors, and
selecting features by the labels inside the folds gives larger ones. The factors describe the null
hypothesis of no signal only. Example: `examples/02_test_against_chance.py`.

**One added feature.** Let a least-squares or ridge model be compared with the same model plus one
useless feature, on common folds. For rows of comparable leverage, the paired differences satisfy

  C / D ≈ (1−u)³ (1 + 3(K−2)u),

with u as above for the smaller model. The ratio exceeds 1 for a wide range of model sizes, so the
conventional paired interval is too short. `paired_cv_test` estimates the same term from the data for any
pair of learners with deletion formulas. Example: `examples/03_nested_feature_addition.py`.

**One pair of folds for networks.** C is a sum over the K(K−1)/2 pairs of folds. When training is
expensive, one pair can be read by one forward pass on one model and one reverse pass on the other, and
scaled by K(K−1)/2. All K models still give the estimate and D. The reading is noisier than the average over all
pairs, and it relies on exchangeable folds. Two rounds and a t quantile account for part of that noise.
Example: `examples/04_pytorch_two_fold_probe.py`.
