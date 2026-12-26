# Five intervals for one comparison of two learners

```bash
python -m reproduce.five_intervals                    # 2,000 data sets per learner, about three minutes
python -m reproduce.five_intervals --full --jobs 16   # 100,000 data sets per learner
```

Ten-fold cross-validation compares two versions of a learner whose penalties differ by one, and five intervals are
built for the difference of their errors. The simulated data are those of A. Bayle, L. Janson and L. Mackey,
[The Relative Instability of Model Comparison with Cross-validation](https://proceedings.mlr.press/v306/bayle26a.html),
ICML 2026. The script was written from the text of the papers cited here. It does not use the code of Bayle et al.

**Data.** 1,000 rows in ten folds of 100, `y = X b + e`, ten independent standard normal features,
`b = (3, 1, -5, 3, 0, 0, 0, 0, 0, 0)`, normal noise with standard deviation 10, no intercept, squared error.

**Learners.** The penalties are `p = sqrt(n)` and `p = sqrt(n) + 1`, where `n` is the number of rows of the fit:
900, and 800 for the inner fits of nested cross-validation.

- Soft threshold: least squares, then every coefficient moves towards zero by `p / n`, equation (5) of the paper.
- Lasso: the minimiser of `|y - X b|^2 / (2 n) + (p / n) |b|_1`, equation (4). The simulations of the paper choose
  the first penalty by an inner cross-validation. Here it is `sqrt(n)`, as for the other two learners.
- Ridge: the minimiser of `|y - X b|^2 + p |b|^2`. The paper does not print a formula for ridge.

**Target.** The mean over the ten models of the first split of the difference of true errors, which for one pair of
models is `|b1 - b|^2 - |b2 - b|^2`. It is the test error of the paper, its equation (6), and all five intervals are
counted against it. Two of them were proposed for other targets: the corrected t interval for the average over all
training sets of the same size, nested cross-validation for the model trained on all rows.

**Intervals.** The level is 95%, `d` is the difference of the two losses of a row, `N = 1000`. A fit counts once per
learner.

| Name in the table | Centre and half length | Fits | Source |
|---|---|---|---|
| `conventional` | mean of `d`; `1.96 sqrt(D / N)`, with the mean `D` over folds of the variance of `d` within a fold | 10 | P. Bayle, A. Bayle, L. Janson, L. Mackey, NeurIPS 2020 |
| `two intervals` | mean of `d`; the sum of the half lengths of a 97.5% interval for each learner | 10 | Proposition 6.1 of the ICML 2026 paper |
| `10 x 10, corrected t` | mean over ten rounds of ten folds; `t(0.975, 99) sqrt((1/100 + 1/9) s^2)`, with the variance `s^2` of the 100 fold means | 100 | C. Nadeau, Y. Bengio, Machine Learning 2003; R. Bouckaert, E. Frank, PAKDD 2004 |
| `nested` | nested cross-validation with 200 random splits, and 40 more to correct the bias | 11,400 | S. Bates, T. Hastie, R. Tibshirani, JASA 2024 |
| `one more fit` | mean of `d`; `2.05 sqrt((D + 10 G) / N)`, as `cvtrace.onefit_bar` | 11 | this package |

`nested` follows the function `nested_cv` of the authors' R package
[nestedcv](https://github.com/stephenbates19/nestedcv) (commit `7f9d5ae`, MIT License, Copyright (c) 2020 Stephen
Bates), rewritten in Python, with `d` in place of the loss of one learner. Its inflation factor is kept between 1 and
`sqrt(10)`.

**Output.** `results/five_intervals.csv`, one row per learner and interval: `fits`; `data_sets`, a tenth of the others
for `nested`; `coverage` and its standard error `error`, in percent; `length`, the mean half length divided by 1.96
standard deviations of the mean of `d` minus the target, and its standard error `length_error`.

**More settings.** [two_learners/](two_learners/README.md) has the same data with penalties that are far apart, and public
tables.

**Tests.** `tests/test_five_intervals.py` compares `nested` with a version that fits one model after another, and the
default run with the recorded output of two programs that were written separately (`pytest -m slow`).
