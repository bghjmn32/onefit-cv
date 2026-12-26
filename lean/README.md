# Error bars for K-fold cross-validation: a Lean library

`K`-fold cross-validation trains `K` models and reports the average `R̂` of the held-out losses. An
error bar for the average risk `R̄` of these models needs an estimate of the variance of `R̂ - R̄`.
This library contains machine-checked proofs about this variance: what the textbook interval omits, what one more fit or
the recorded training runs show of it, and how long an interval must be without them.

**1,436 modules, 267,475 lines, 13,623 theorems and lemmas. No `sorry`; the only axioms are
Lean's three standard ones.** It is written for Lean 4.37.1 and Mathlib v4.37.1.

| file | content |
|---|---|
| [`Headline.lean`](Headline.lean) | the 106 main theorems, each with a description of its statement |
| [`THEOREM-MAP.md`](THEOREM-MAP.md) | one row for each of them: what it says, the module that proves it, the function of the Python package |
| [`BUILD.md`](BUILD.md) | how to build the library: versions, steps, time, disk, what can go wrong |
| [`TRUST.md`](TRUST.md) | the 446 definitions that a reader has to read in order to know what the main theorems say; no proof has to be read |
| [`MODULES.md`](MODULES.md) | all modules with their contents |
| [`logs/`](logs) | the output of the build and of the checks |

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

    bash scripts/fetch_vendor_deps.sh
    lake exe cache get
    LEAN_NUM_THREADS=4 lake build

The first command downloads one file of another project at a fixed commit and checks its SHA-256, see
[vendor/README.md](vendor/README.md). The second downloads the compiled Mathlib. The third compiles this library: 22 minutes from an empty
directory with four jobs. One job uses up to 6.6 GB of memory; most of it is the compiled Mathlib, which the jobs share.
Without `LEAN_NUM_THREADS` Lake starts one job per core. The build gives no warnings.

Lean, Mathlib and this library take about 24 GB of disk, of which 10.7 GB can be deleted after the build.
[BUILD.md](BUILD.md) has the versions, every step with its output, and help if something fails.

On GitHub the workflow `lean` (`.github/workflows/lean.yml`) runs these commands and the first two checks of the section
"Check". It is started by hand.

## Find a theorem

**By subject.** Search the table, for instance for a word or for a function of the package:

    grep -i "leave-one-out" THEOREM-MAP.md
    grep "size_bar" THEOREM-MAP.md

For a result of the paper start from [CLAIM_TO_CODE_MAP.md](../docs/CLAIM_TO_CODE_MAP.md). For everything below the main
theorems search `MODULES.md`.

**By name.** The main theorems are called `Headline.…`. After the build, Lean prints a statement and the axioms its proof
uses:

    lake env lean --stdin <<'END'
    import Headline
    #check @Headline.same_law_of_seed
    #print axioms Headline.same_law_of_seed
    END

It prints

    @Headline.same_law_of_seed : ∀ {Z : Type u_1} {Ω : Type u_2} {𝒮 : Type u_3} {τ : Type u_4} [inst : MeasurableSpace Ω]
      [inst_1 : MeasurableSpace 𝒮] {m : ℕ} (ν : MeasureTheory.Measure Ω) (μ : MeasureTheory.Measure 𝒮)
      (T : 𝒮 → (Fin m → Z) → Z → ℝ),
      (∀ (y : Fin m → Z) (z : Z), Measurable fun s => T s y z) →
        ∀ (seed : τ → Ω → 𝒮),
          (∀ (t : τ), MeasureTheory.MeasurePreserving (seed t) ν μ) →
            ∀ (g : Equiv.Perm (Fin m) → 𝒮 → 𝒮),
              (∀ (σ : Equiv.Perm (Fin m)), MeasureTheory.MeasurePreserving (g σ) μ μ) →
                (∀ (σ : Equiv.Perm (Fin m)) (s : 𝒮) (y : Fin m → Z) (z : Z), T s (y ∘ ⇑σ) z = T (g σ s) y z) →
                  ∀ (t t' : τ) (σ : Equiv.Perm (Fin m)),
                    ProbabilityTheory.IdentDistrib (fun u q => T (seed t u) (q.1 ∘ ⇑σ) q.2)
                      (fun u q => T (seed t' u) q.1 q.2) ν ν
    'Headline.same_law_of_seed' depends on axioms: [propext, Classical.choice, Quot.sound]

The last line has to read `[propext, Classical.choice, Quot.sound]`, or a part of it. `sorryAx` in this place would mean
that a proof is missing.

**From the statement to the proof.** The comment above each statement in `Headline.lean` ends with the name of the theorem
in the library and its module, for example "In the library: `Reciprocity.same_law_of_seed` in
`Reciprocity.HeadlineCoupled`". This module is the file `Reciprocity/HeadlineCoupled.lean`.

**What the words of a statement mean.** 78 of the 106 statements use definitions of Mathlib only and can be read as they
stand. For the others `TRUST.md` lists the definitions they use, with the file and the line of each.

## What is proved

* What the textbook interval omits. Take any learner that treats its training rows alike, or does so once its own
  randomness is averaged out, and any sample size; no stability is assumed. The covariance between the folds is then the
  slope of a curve times a coefficient between `-1` and `1`. The curve is the covariance of the losses of two models at a
  new row as a function of the number of training rows they share, and the slope is taken at the overlap of two folds. The
  coefficient compares the effect of row `j` on the loss at row `i` with the effect of row `i` on the loss at row `j`. The
  slope is bounded by a concave function of the correlation of two fold models, and this bound is attained at every value of
  the correlation. It also holds when all fits share one random state whose law does not favour any order of the rows.
* Where this covariance can be read. The folds of one run have no test row in common. Two models that are scored on at least
  two common rows show the covariance of their errors: an explicit function of the test losses has exactly this covariance
  as its mean, for any two fits and any sample size. A plan in which any two models share two test rows therefore has an
  exactly unbiased estimate of its variance.
* Repeated `K`-fold cross-validation reads its own variance from its losses, without another fit. Take `R ≥ 2` rounds with
  `K ≥ 3` folds of one size, drawn without looking at the data, such that two folds of different rounds share at least two
  rows. An explicit estimate then has a mean of at least the true variance of the mean score about the mean risk, and the
  excess is at most `2/R` times the mean of a second statistic of the same losses. Every fit may draw its own randomness,
  and no stability is assumed.
* The corrected `t` interval (Nadeau and Bengio) for `R` rounds of `K` folds. If all models have the same risk and one
  common seed, the true variance and the mean of the variance estimate are given exactly, for every symmetric learner, every
  sample size and every plan that is fixed or drawn without looking at the data. This mean is at least the true variance
  exactly if the covariance between the folds is at most `(K-1)/(RK) D + (1 - 1/R) W`, where `D` is the mean square of a
  loss minus the risk of its model and `W` is `n` times the mean sample variance of the round means.
* One more fit that is planned before the data are seen, on a second split of the rows or on the training set of one fold
  without some of its rows, gives an estimate of the variance whose mean is never too small, for every such learner and
  every sample size.
* The same holds with rows that are only used for training, for every second split with suitable weights, for seeds that
  depend on each other in any way, and for the difference of two learners. If the second split takes equally many rows
  from every fold, the mean of the estimate exceeds the true variance by a sum of three terms, none of them negative. If,
  in addition, the error is close to normal and the estimate does not spread much, the interval seldom misses, with an
  explicit bound; these two properties are assumed, not proved.
* A smaller estimate from the same fit uses a concave bound instead of a line. For every sample its ratio to the true
  variance is at least the smaller one of the two ratios of its readings to their means. Its mean can be below the true
  variance: in an example with two folds of four rows it is `23/32` of it.
* How large the missing covariance can be if one or two correlations of models with common training rows are known, in the
  limit of many rows: exact formulas, which are attained. The passage from finitely many rows to this limit is not proved
  here.
* Without another fit, a variance estimate that reads only the table of losses and is large enough on average for every
  problem has, on some problem, a mean of at least `1 + μ - ε` times the true variance, for every `ε > 0`. If training
  treats all rows alike, the within-fold estimate times `1 + μ` is large enough on average. Here `μ` is the greatest
  possible ratio of the missing covariance to `D` for such training with `K` folds of `b` rows. Two problems can have
  exactly the same law of the table and different true variances, also with zero-one losses and a learner without
  randomness.
* The same holds for the length of an interval. For every number of folds, every fold size and every `ε > 0` there are a
  symmetric learner without randomness and two problems such that every confidence set from the table of losses that covers
  `R̄` with the nominal probability on one problem is on average at least `√(1 + μ) - ε` times as long as the textbook
  interval on the other one, where the textbook interval is valid up to `ε`. For five folds the factor is at least `1.639`.
* If only the table of losses is kept, a confidence set for `R̄` that is valid on a whole class of
  training problems must, in the worst case, be longer than the textbook interval by a factor that is
  computed exactly: `√2` for one training step, `√(1 + μ_K)` for symmetric training with more steps,
  and `√K` if the order of the training points is fixed by index.
* If the training runs are kept, the factor is 1 and no model has to be retrained: forward and
  backward passes along the recorded runs give the missing covariance. For symmetric training the
  runs of two folds are enough, with one forward and one backward pass.
* How short an interval with one more fit can be: a lower bound for its mean length under one law of the observation follows
  from its miss probability under another law. The library reduces this bound to numerical conditions on two covariance
  matrices; if they hold, an interval `± 1.96 X` that misses with probability at most 5% has a mean `X` of at least `1.54`.
  The conditions are hypotheses of the theorems. That a learner meets them is not proved here.
  For two explicit covariance matrices of 2,200 scores, ten folds and twenty rows from every fold, such conditions are
  verified, and the mean `X` is at least `2.06`. The two matrices are given; they are not derived from learners here.
* The missing covariance has no unbiased estimator from the `n` observations of the run, however often
  one retrains; it has one from `n + 2` observations. If one point is deleted from each of the two
  training sets, the covariance of the two models can be estimated from the run itself.
* Between these two cases: if the final models are kept as well, an interval that uses their
  disagreement on fresh inputs without labels is never longer than the interval from the loss table
  and approaches the textbook length as the disagreement vanishes. In the worst case, however, the
  final models evaluated on a bounded number of fresh points, with or without labels, do not lower
  the factor. Retraining without groups of points gives the missing covariance exactly.
* Releasing the models does not lower the factor. Suppose that everything is released: the data, all parameters of the `K`
  models after every step, all losses and all per-example gradients and Hessians, except those of the training objective
  at one single step. The factor is then still `√(1 + μ_K)`. Once that step is returned, intervals with the nominal
  coverage and the right length can be computed on the same training problems.
* For labels that carry no signal the textbook standard error of the cross-validated error rate is too small in the
  limit of large samples and many independent features: by the factor `√(1 + 2/π) ≈ 1.28` for the nearest-class-mean
  rule with normal features, and by a factor of at most `√(1 + (2/π) μ_K)` for every rule that weights a feature by a
  symmetric function of its label-signed training values. This bound is attained; it is `1.44` for five folds and
  `1.80` for ten. The theorems are about the variance of the error rate; asymptotic normality and the area under the
  curve are not treated.
* For an arbitrary learner the missing covariance can be read from models retrained without single points. The interval has
  the nominal coverage if deleting a point moves every held-out loss by `O(1/√n)` and the tables of these changes are bounded
  in operator norm. A random forest already contains the trees that are needed for these deletions; for stable gradient
  training of any length the correction is read from the stored runs, without retraining.
* If the learner can only be run as a black box, two more fits are enough: the first leaves out a random
  group of one fold, the second a random group of another fold chosen after the first fit has been read.
* One more fit is already enough if the group it leaves out is drawn after the held-out losses have been read. The same
  fit can take the place of one of the `K` ordinary fits, so that no more than `K` models are trained in total. Two more
  fits give a more precise reading.
* What makes these fits work is the look, not their number. For every number `M` of fits planned in advance there is a
  class of learners for which one fit planned after a look at the losses reads the missing covariance, while every method
  that has `M` planned fits misses it for some learner of the class by at least `1/(5(K+M))` of the within-fold variance,
  with probability at least 0.39, even if it reads the full models. This does not contradict what is said above about one
  planned fit: its estimate is never too small on average, but it can be too large.
* If every training step contracts distances, for example with a fixed step size and a ridge penalty, the missing
  covariance is `O(1/n)` for any number of steps, and the textbook interval has the nominal coverage.
* A stopping time, a penalty or another quantity may be chosen from the training data. When a point is deleted, the
  chosen value can be kept: the interval has the nominal coverage for every rule that stays, with high probability, in
  a window fixed in advance in which the models are close to each other.
* The statements on loss tables and on training runs also hold for the model that is deployed: if the
  target is the risk of the model trained on all `n` points instead of the average `R̄` over the `K`
  models, the factor is the same, and the interval read from the training runs covers both risks
  together.
* These readings are also proved without bounds on losses and responses, for fine-tuning
  transformers with momentum gradient descent and with AdamW, for initial values and batches drawn at
  random, and for the comparison of two training runs from public records.

Here `μ_K = (K-1) ((K-2)/(K-1))^{K-2}`.

## Check

    lake env bash scripts/check.sh 8

This prints the axioms of the main theorems, walks through all constants of the library and
everything they use and lists the axioms reached (`Audit.lean`), checks every module again with
Lean's kernel (`leanchecker`), and exports all theorems and checks them with an independent kernel
(`leanexport`, `nanoda_bin`). All programs are part of the Lean toolchain; the number is the number of
processes. Each process of `leanchecker` uses one thread and up to 4 GB of memory. The output of our own run is in
`logs/`:

* `headline.txt`: all 106 main theorems depend on `propext`, `Classical.choice` and `Quot.sound` only;
* `axioms.txt`: 36,469 constants of the library, 28,926 of them theorems (automatically generated ones
  included); with everything they use, 120,657 constants were visited and no other axiom was reached; the library
  declares no axiom;
* `leanchecker.txt`: 1,439 of 1,439 modules accepted by Lean's kernel;
* `nanoda.txt`: 16,239 theorems, all that are written in the library and those that Lean derives from its
  structures, with everything they use: 114,228 declarations accepted by the independent kernel, no errors.

## Layout

| directory | modules | lines | content |
|---|---|---|---|
| `CVNet` | 443 | 77,469 | training rules and the class of problems; bounds along training trajectories; normal approximation; reading the covariance from recorded runs (one pass, two folds, unbounded losses); transformers; AdamW and other smooth optimizers; random seeds; loss tables of learners that see only second moments; what cannot be estimated without bias from the data of one run |
| `EchoFit` | 68 | 11,146 | two more fits, the second planned after the first has been read: a valid interval for every symmetric learner that is stable under deletions, without looking inside the training |
| `BlindFit` | 30 | 4,155 | fits planned before any result is read: for every number of them there are learners for which they miss the correction, while two fits, the second planned after the first has been read, find it |
| `OneFit` | 60 | 11,121 | one more fit is enough if it is planned after the held-out losses have been read; the same fit can replace one of the `K` ordinary fits, so that no more than `K` models are trained in total |
| `NoSignal` | 51 | 10,165 | classifiers on data without signal: the exact limit of the variance of the cross-validated accuracy, and the factor by which the conventional standard error is too small |
| `Freeze` | 29 | 4,684 | choices made during training, such as the stopping time or a penalty, can be kept fixed when points are deleted; training with contracting steps, for which the textbook interval is right |
| `PolyPrice` | 83 | 17,977 | the price of keeping only loss tables, for gradient training with any number of steps and for the three orders of training; the same for the model trained on all data |
| `Ladder` | 43 | 9,418 | four things that can be kept from one cross-validation run, and the length of the shortest honest interval for each |
| `Reciprocity` | 75 | 9,883 | the covariance that the textbook error bar omits: the slope of the shared-rows curve times reciprocity, its sharp bound by one correlation, arbitrary resampling schemes, and one more fit planned in advance, with the exact excess of its estimate, a bound on how often its interval misses, and a smaller estimate from a concave bound |
| `DoubleDifference` | 33 | 5,182 | two models that are scored on common test rows show the covariance of their errors: an exactly unbiased variance estimate for every plan in which any two models share two test rows, and error bars for repeated cross-validation that are read from its own losses and are never too short on average; what the corrected `t` interval reads |
| `LengthBound` | 17 | 3,078 | the mean length of an error bar that may use one more fit: a lower bound for one member of a class from the miss probability under another member, reduced to conditions on the covariance matrices of two jointly normal observations, which are verified for two explicit matrices |
| `WorstCase` | 5 | 906 | the largest covariance between the folds, in the limit of many rows, that one or two readings from models with common training rows allow |
| `Secret` | 72 | 11,193 | one training objective is withheld: the full price remains although all models, all losses and all other derivatives are released, and it disappears on the same training problems once that step is returned |
| `PubRecord` | 68 | 10,399 | comparing two training runs from public records |
| `OpenPrice` | 17 | 6,272 | two gradient steps of a public deterministic rule on a small network: the price when all labels and all held-out predictions are kept |
| `OpenInterp` | 31 | 8,014 | a two-layer network trained by gradient flow to zero training error: the price when all labels and the whole table of predictions of the fold models are kept |
| `NetPrice` | 32 | 9,639 | the price for one training step of a network, and for methods that see the whole sample |
| `PriceLean` | 132 | 27,483 | the price for general learners, for ridge regression, gradient descent and mirror descent on linear models; what the loss table alone says about the variance |
| `BB` | 33 | 6,344 | the price when all data, all fold models and the final model are public |
| `ZO` | 22 | 5,514 | the price for the misclassification loss |
| `BW` | 21 | 3,934 | the misclassification loss when all data and models are public |
| `Stein` | 45 | 7,087 | normal approximation by replacing coordinates; impossibility results for classifiers given by moment rules |
| `Bridges` | 5 | 642 | four small results on tables of retraining differences |
| `FiniteCV` | 10 | 3,004 | finite-sample identities and bounds; needs only Lean's core library |
| `CVBasics` | 11 | 2,766 | definitions of folds, learners and loss tables, and two-point experiments, used by `Stein` |

The library uses two files of other Lean projects, both under the Apache License 2.0. `vendor/` contains one of them, and
`scripts/fetch_vendor_deps.sh` fetches the other, see `vendor/README.md`.
