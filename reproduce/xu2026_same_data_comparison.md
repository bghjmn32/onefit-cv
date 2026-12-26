# OneFit beside plug-in intervals, on the same data

```bash
python reproduce/xu2026_same_data_comparison.py   # one second, reads recorded counts
```

arXiv:2612.26897v1, *Cross-validation Inference for Comparing Procedures with Similar Predictive Performance*, derives the limits of the cross-validated difference of two risks for smooth and nonsmooth learners of
fixed dimension, with the interaction of training and validation rows, and builds intervals for known settings from them:
plug-in quadratic, plug-in mixed and plug-in path. Its simulation design (Section S6.2), its target and its estimate are
used here without a change. All intervals of a design are computed from the same replications.

| Design | Folds, rows | Replications | Within-fold Wald | Plug-in | OneFit | Mean length, OneFit / plug-in |
|---|---|--:|--:|--:|--:|--:|
| nested least squares, added coefficients 0 | 5, 1,000 | 3,000 | 83.50% | 95.30% (quadratic) | 98.10% | 0.995652 |
| ridge against reduced least squares, correlation 0.6 | 5, 1,000 | 3,000 | 91.83% | 95.93% (mixed) | 97.37% | 0.923612 |
| Lasso, independent design | 10, 10,000 | 5,000 | 84.86% | 95.20% (path) | 96.32% | 1.184123 |

- **First two rows.** The plug-in intervals were computed by the program that its authors released, on its own
  replications. The estimates of both programs agree to 1e-14.
- **Third row.** This is our paired re-implementation of all three intervals from the text of the paper, not a run of the
  released program. It divides the covariance of the scores by `N - 1`, the released program by `N`.
- **Reading.** For nested least squares both intervals have about the same mean length; the plug-in interval is closer to 95%,
  and its misses are more balanced. For the Lasso OneFit is 18% longer, and it misses mostly on one side. A coverage above
  95% is not better calibration.
- **Cost.** OneFit trains each learner once more on the rows outside one new fold. The plug-in intervals need one or two
  auxiliary fits on all rows and a simulation of the limit, and they need the setting to be known.
- **Published values.** Table S4 of the reference, Lasso with independent design and 1,000 rows, 2,000 replications: 85.25%
  for the within-fold Wald, 95.25% for the path-variance Wald and 94.95% for the plug-in path interval. Most of the gain in
  this example comes from the standard error of the path.

**From no signal to a strong one.** The nested least-squares design with 5,000 rows and both added coefficients equal to
`h / sqrt(2 N)`, 10,000 replications for every `h`. This extends the published design.

| `h` | Within-fold Wald | OneFit | Mean length, OneFit / within-fold |
|--:|--:|--:|--:|
| 0 | 83.36% | 98.35% | 1.545 |
| 2 | 87.25% | 97.70% | 1.265 |
| 4.5 | 92.63% | 96.05% | 1.106 |
| 8 | 94.16% | 95.67% | 1.066 |
| 50 | 94.68% | 95.72% | 1.047 |

Section 8 of the reference asks whether intervals that adapt to an unknown local drift can be uniformly valid without
losing the precision gained by cancellation. The [certificate](nested_ols_uniform_certificate.md) treats this question for
one design, nested Gaussian least squares with five folds and two added variables, over the closed unit ball
`||beta||_2 <= 1` of the added coefficients. Weak signals under variable selection, which
Section 8 names as well, are not treated.

The file `frozen/xu2026_same_data.json` has counts and moments only. Code and raw data of the reference are not
redistributed; they are in its ancillary files.
