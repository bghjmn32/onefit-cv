# Certificate for a lower bound on the expected length

```bash
python -m reproduce.lower_bound_certificate   # about fifteen seconds, standard library only
```

**Setting.** Ten folds of 200 rows, so `N = 2000`, every model is trained on 1,800 rows, and two models of the
cross-validation share 1,600 of them. One more model is trained without a new fold of 200 rows. The old folds and the
new one are fixed in advance. The new fold may be random, with any distribution that is independent of the data and of
the random numbers of the learner.

An interval is the cross-validation estimate plus and minus a half length. The half length may be any function of the
losses of all models on all rows, of the folds and of random numbers of its own. The same function is used for every
learner. `X` is the half length divided by `1.96 sqrt(D / N)`, with the true value of `D`, the variance of a loss
around the error of its model. The interval misses if it does not contain the average error of the ten models.

**Statement.** If the interval misses with probability at most `a` for every symmetric learner, then the expectation
of `X` under the Gaussian model `P0` is larger than

| `a` | bound, rounded down |
|---|---|
| 5% | 1.5426 |
| 6% | 1.4752 |
| 7% | 1.4163 |

Of the condition on the misses, only the part for a second model, `P1`, is used. The expectation is over the random
numbers of the learner, the data, the choice of the new fold and the random numbers of the interval.

**The models `P0` and `P1`.** The losses are jointly normal. The loss on a row outside the training set is the offset
of the model, with mean 0 and variance 1000 and independent for different training sets, plus a normal variable with
mean 0 and variance 1, so `D = 1`. Losses on training rows are 0. For two models with `c` common training rows, the
second parts have on the same row the covariance `r(c)`, and on two different rows the covariance
`q (r(c + 1) - r(c))` if each of the two rows is a training row of the other model, otherwise 0. In both models
`r(1800) = 1`. For `c < 1800`, with binomial coefficients `C`,

| Model | `r(c)` | `q` |
|---|---|---|
| `P0` | `0.724 - 1.24 arccos(c / 1800) / pi` | 0.45 |
| `P1` | `0.166 C(c, 2) / C(1800, 2) + 0.5327 C(c, 3) / C(1800, 3)` | 1 |

Both are limits of symmetric learners on a population of `M` labels as `M` grows.

**What the program checks.** Let `T` be the logarithm of the likelihood ratio of `P1` to `P0`.

1. Limits for the mean, the variance and the third and fourth cumulant of `T` under `P0`. They hold for every way to
   take 200 rows from the ten old folds: a recursion over the folds covers all with at most 198 rows from one fold,
   and 199 rows with 1 are treated apart. With 200 rows from one fold the new model is an old one.
2. Under `P1` the standard deviation of the error, given everything that is observed, is at least 1.5991.
3. For three multipliers `m`, a polynomial of degree four in `t` is below `x + m exp(t) P(|Z| > 1.96 x / 1.5991)` for
   every `t` and every `x >= 0`, with a standard normal `Z`.
4. The expectation of this polynomial at `T`, minus `m a`, is larger than the bound in the table.

All numbers are intervals with integer ends, rounded outwards. A check that fails raises an error, and `PASS` is
printed after the last one. That the four points imply the statement is a proof on paper, which the program does not
check and this repository does not contain. One step of it is checked in Lean: for any two jointly normal models with
nonsingular covariance matrices, points 1 and 2 imply that the expectation of `X` under `P0` is at least
`1.9038 - 7.26 a`, which is 1.5408 for 5% and 1.4682 for 6%
([`Headline.half_width_ge_of_covariances`](../lean/Headline.lean#L4224)). That `P0` and `P1` are limits of learners is
not checked in Lean.
