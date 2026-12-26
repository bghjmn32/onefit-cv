# Reproducing the numbers of the paper

Run every command from the root of the checkout, after

```bash
pip install ".[torch,benchmarks,features,riboflavin]"
```

For scripts with two sizes, `--smoke` is the default. It uses simulated data, runs offline on one thread
and takes a few seconds to about half a minute, `five_intervals` about three minutes. It tests the code, and
its coverages carry a Monte Carlo error of several points. `--full` runs the cells of the
experiment that the script covers.

**Commands that need no training and no download:**

```bash
python reproduce/paired_decisions.py                                  # Table 1 (calls, miscoverage %) and 2x2 flags, 5 seconds
python reproduce/f4_onesided_direction.py                             # Appendix G one-sided F4 table, 1 second
python reproduce/nested_cv_comparison.py                              # Table 2, 1 second
python reproduce/paper_figures.py                                     # the numbers of all four figures, 5 seconds
python reproduce/nested_ols_uniform_certificate.py --rebuild-tables   # bound of the miscoverage, a minute
python reproduce/nested_ols_uniform_certificate.py --integer-verify   # the same, and again in 64-bit integers
python reproduce/xu2026_same_data_comparison.py                       # beside the plug-in intervals, 1 second
```

**Two learners, one more fit of each.** `python -m reproduce.two_learners --data-dir DIR` computes the tables of this
comparison from stored runs: simulated data, nine public tables and a public benchmark. The runs are not part of this
repository. Without `--data-dir` the command makes small ones first and prints the same tables, in ten seconds and without a
download, see [two_learners/README.md](two_learners/README.md).
`python -m reproduce.five_intervals` repeats one comparison of the simulated data from the start, see
[five_intervals.md](five_intervals.md).

## What belongs to which part of the paper

| In the paper | Command (`python -m reproduce.<name>`) | Output |
|---|---|---|
| Section 2, Figure 1 (mechanism) and Appendix C.2 (parity counterexample) | `paper_figures` | the factor `1 + mu` = 4.516494 for ten folds of 200 rows, the two numerical examples, and the ratio 11 of the parity flip |
| Section 5, Figure 2: 96-setting 2x2 miscoverage attribution and H2 loss smoothness | `paper_figures` | 2x2 miscoverage rates and flagged counts (`64, 46, 5, 4` of 96), and H2 `Q / D` quartiles and detections across 0-1, Brier and log losses |
| Appendix G, table of one-sided tests on the unstable pair F4 | `f4_onesided_direction` | false calls of the seven rules of the table and one more among 286 comparisons with Wilson intervals, detections among 1,214, plus two supplementary simulated benchmarks |
| Section 5, Table 1, block A: 10,500 comparisons of seven pairs; block B: 28,800 fresh ones in 96 settings; block C: two sparse simulated benchmarks with 200,000 each | `paired_decisions` | correct and wrong calls, symmetric miscoverage % of the four rules, 96-setting 2x2 flags, paired differences with 97.5% intervals, and the calls of Proposition 6.1 of Bayle et al. (2026) |
| Section 5, Table 2: matched nested cross-validation, with the timing | `nested_cv_comparison` | calls and misses of three rules on the same 1,400 comparisons, which detections they share, and the median time ratios 248.223 and 244.610 from 100 paired trials each |
| Section 3, Theorem 4, with the proof and the certificate in Appendix D | `nested_ols_uniform_certificate --rebuild-tables --integer-verify`, see [its page](nested_ols_uniform_certificate.md) | the bounds |
| Section 5, Table 3, and in Appendix G the full paired comparisons and the extension to a nonzero signal | `xu2026_same_data_comparison`, from recorded results, see [its page](xu2026_same_data_comparison.md) | coverages, misses on both sides, ratios of the lengths |
| Appendix G: the tables of the eight pools, of the transitions between OneFit and stopping early, of scoring by the sign (seven pairs and 96 settings), and of one pair under three losses | `paired_decisions` | the counts of these tables |
| Appendices C and G: the length against Q / D, and the 96 settings by the size of the lead | `paper_figures` | every plotted number and the counts |
| All four figures as pictures | `paper_figures --render-pptx OUT --export-pdf` | slides with editable shapes, and PDF files |

All of these commands read recorded results and train nothing. Each compares its results with the numbers of the paper, ends
with `PASS` if all agree, and prints `FAIL` and has the exit code 1 if one differs. `tests/test_paper_main_reproduce.py` runs
them, and tests with changed inputs that they fail.

Details to know:

- The paper uses the fixed multiple `sqrt(1 + K / (K - 1))` with three decimals, 1.453 for ten folds, and so do these scripts.
- In Table 1, block C, the fixed multiple makes 249 wrong calls in 200,000 for the soft threshold: 0.1245 per 100, which
  is 0.12 with two decimals.
- The intervals of Table 1, block B, resample the eight pools 20,000 times. With so few pools all 6,435 ways to draw them can be
  listed, and the script prints the interval of this complete list as well. The difference to the table-only rule for five
  folds, -20 with [-50, +15], cannot be told from zero. This does not show that the two rules are equal.
- In Table 2 the ratio of the times is the median of 100 ratios, each formed within one trial. The script computes it from
  `nested_cv_timing_pertrial.csv`, the recorded seconds of 400 paired trials, 100 for each data set and number of rows, with
  the same trial numbers as the 1,400 comparisons: 248.223 for the flight delays with 700 rows and 244.610 with 1,000. It
  also compares them with the summary `nested_cv_timing.csv`. The seconds are stored at full IEEE-754 double precision, reproducing 248.223 and 244.610 directly. The ratio of the two medians is
  another number, which the script prints too.
  The times of the two methods are comparable for the flight delays only, with five learners on both sides. For HIGGS nested
  cross-validation was timed with three learners, and 11 fits with five.
- OneFit makes 87.8% as many detections as nested cross-validation on the three stable pairs of flight delays. It makes 79.3% of
  the *same* detections, 176 of 222.

## Supplementary scripts

Most of these scripts are experiments on the interval of a single model and on other kinds of extra fits; `two_learners`,
`five_intervals` and `paired_power` compare two learners in further settings. **None of them makes a figure or a table of the
paper**, and the numbers `1`, `2`, `3` and the letter `A` in their file names are not numbers of
the paper. The names stay because other files refer to them.

| Item | Command (`python -m reproduce.<name>`) | Output in `results/` |
|---|---|---|
| An error table cannot tell which interval is too short | `fig1_ordinary_pair --full --jobs 8` | `fig1_ordinary_pair.csv`, `.pdf` |
| The coverage lost by the conventional interval lies on one curve | `fig2_one_number_curve --full --jobs 16 --download` | `fig2_one_number_curve.csv`, `.pdf` |
| Error bars at matched training cost | `tab2_matched_cost --full --jobs 16 --download` | `tab2_matched_cost.csv` |
| Is the score better than chance? | `tab3_against_chance --full --jobs 16 --download` | `tab3_against_chance.csv` |
| One added feature | `added_feature --full --jobs 16 --download`, also with `--split-pool` | `added_feature.csv` |
| 96-cell suite, fold models and deployed model | `suite_96cells_and_probes --full --part deployed --jobs 16 --download` | `suite_deployed.csv` |
| Networks, one pair of folds against all pairs | `suite_96cells_and_probes --full --part networks --jobs 16 --download` | `suite_networks.csv` |
| Leaderboard of eight networks | `suite_96cells_and_probes --full --part leaderboard --jobs 16 --download` | `suite_leaderboard.csv` |
| Fine-tuning a small BERT | `finetune_two_folds --full` | `finetune_two_folds.csv` |
| Memorizing learners: lookup rule, wide networks, two populations | `memorizing_networks --full --jobs 16` | `memorizing_networks.csv` |
| Figure: disagreement of two fold models | `figA_disagreement --full --jobs 8` | `figA_disagreement.csv`, `.pdf` |
| Figure: coverage against training cost | `figA_cost --full --jobs 16 --download` | `figA_cost.pdf`, from `tab2_matched_cost.csv` |
| Figure: extra fits, chosen in sequence or planned | `figA_echo --full --jobs 16` | `figA_echo.csv`, `.pdf` |
| Paired adaptive vs preset intervals with two and four extra fits | `adaptive_vs_preset`, prints recorded results | none |
| Figure: two worlds, zero training error | `figA_two_worlds`, prints recorded results | none |
| Equal-width comparison: a constant learned on other data, and the lower tail of 206 settings | `leave_one_group_out`, from recorded results | `leave_one_group_out.csv`, `equal_width_tail.csv` |
| Repeated cross-validation: seven error bars in 464 settings | `repeated_rounds`, from recorded results, with `--figure picture.pdf` also the picture | none, prints the tables |
| Coverage, budget and scaling tables | `tables --preset paper --jobs 16 --download` | `coverage.csv`, `budget.csv`, `scaling.csv` |
| Paired comparison: level and power | `paired_power --preset paper --jobs 16 --download` | see `--help` |
| Two learners: seven intervals on simulated data, nine tables and a public benchmark, see [two_learners/README.md](two_learners/README.md) | `two_learners --data-dir DIR` | nine `.csv` files in `two_learners/` |
| Five intervals for one comparison of two learners, on the data of Bayle et al. (2026), see [five_intervals.md](five_intervals.md) | `five_intervals --full --jobs 16` | `five_intervals.csv` |
| Certificate for a lower bound on the expected length, see [lower_bound_certificate.md](lower_bound_certificate.md) | `lower_bound_certificate` | none, prints the bounds |
| User guide: how often `cross_val_ci` contains the truth, 27 settings (not in the paper) | `interface_coverage --full --jobs 8` | none, prints the table |
| User guide: length by size of the data, after two extra fits and, with `--extra-fits 1`, after one new fold (not in the paper) | `interface_coverage --full --jobs 8 --length` | none, prints the table |
| Networks: coverage of `cvtrace.torch` (not in the paper) | `torch_coverage --full --jobs 8` | see `--help` |
| Networks: time and memory of `StreamingProbe` (not in the paper) | `torch_cost --full` | see `--help` |

For `tables` and `paired_power` the short check is `--preset smoke --download`;
their options are described in
[docs/REPRODUCIBILITY.md](../docs/REPRODUCIBILITY.md). The old names `python -m benchmarks.reproduce_tables`,
`benchmarks.reproduce_paired_power`, `benchmarks.datasets` and `benchmarks.simulation` still work.

The figures are vector PDF files at print size. LaTeX with the `times` package sets their text if it is
installed; otherwise matplotlib does. Without matplotlib the tables are still written. `figA_cost` runs no
experiment of its own: it draws `tab2_matched_cost.csv` from the output directory and makes that table first
if it is missing.

## Recorded results

`paired_decisions`, `f4_onesided_direction`, `nested_cv_comparison`, `paper_figures` and `xu2026_same_data_comparison` train
nothing and read the files of `frozen/` that hold summaries of the runs behind the paper, so anyone can recompute the tables
from the same numbers. `adaptive_vs_preset`, `leave_one_group_out`, `repeated_rounds` and `figA_two_worlds` likewise read
recorded runs of those supplementary experiments from `frozen/`.

| File in `frozen/` | Content | SHA-256 |
|---|---|---|
| `adaptive_vs_preset.json` | Six settings, 20,925 paired runs per budget, coverage, widths, scores and covariance errors | `aa56928db063c5951ad345fab909f7b4e3b388451cafb558b6c555b2dd248344` |
| `equal_width_settings.csv` | the 206 five-fold settings: data, learner, loss, n, number of simulated or drawn data sets; for one pair of folds and for all ten pairs the covering intervals, the relative width and the relative interval score | `938f9c250b1de23f384625d7b97131480e4677598f595553e640db3dc86431d3` |
| `equal_width_multipliers.csv` | the same three numbers for the conventional interval times 1, 1.005, ..., 2.2 in every setting | `27f482be6687268de99d53b43db8bd5f11bd5a63339204a3b87596c1a581c180` |
| `repeated_rounds.csv` | 464 settings of repeated cross-validation: learner, data, rows, loss, folds, rounds, number of runs; for seven error bars the coverage in percent and the length relative to the interval with the true variance, and the coverage of the average error over all training sets | `2e13aeedd063f16b5aaf9ee0d66c71616f81404d822a579aa0e022ff7294acd3` |
| `seven_pairs_and_f4.npz` | all 24,000 comparisons of eight pairs with ten folds, 500 for each number of rows: `F1` to `F4` with the squared error, `H1` to `H4` with the 0-1, Brier and log loss. In addition to the five numbers of `paired_decisions.npz`: the variance of the fold means, the variances within a fold of the loss of each learner, a mark for the certificate of bounded losses, and the half length of a rule with one fit and a reciprocal coupling | `ac29f6397f4d6342e7e42a7f521b869c3f4047961cf8a0e61540a85d2bb63811` |
| `sparse_synthetic.npz` | three simulated benchmarks after Bayle et al. (2026) with 1,000 rows, ten folds and 200,000 comparisons each: soft threshold nearly tied, soft threshold and lasso separated. Estimate, target, variance within a fold and reading in single precision, which gives the same counts as double precision | `9782803818ef6bf7ffa8ed52b696312bf7384ac52a28e19a314e8dfd230c2d88` |
| `nested_cv_1400.csv` | the 1,400 comparisons of Table 2, with the center and the half length of the nested interval | `090441b849d5ffcf1c10154cff0bd301ac55a7481a45fbb16f70963ab4e8458b` |
| `nested_cv_timing.csv` | medians of the wall clock for 2,850 and for 11 fits, the median ratio, and the number of learners in each timing | `1a96d0ffb6eb18fe5e884b45b93f1f880ffc2d1c7792bf039d5e59b5fbb4349f` |
| `nested_cv_timing_pertrial.csv` | the 400 paired trials behind these medians: data set, rows, trial, seconds and number of fits of nested cross-validation, seconds of the 11 fits, and their ratio (full IEEE-754 double precision, LF line ends) | `729db8626db36bdfc3872b24cad8473388e045028fecd01ecea2a2f55f3259cf` |
| `confirm96_settings.csv` | the 96 fresh settings: counts of five intervals scored by the sign, the lead in standard deviations of the error, the relative length | `5969c049224f6a9413141a01b28c5910a067a9cee0e3ff211a49ff9f513ea901` |
| `paired_decisions.npz` | for each of 10,500 comparisons of seven pairs (`F1` to `F4`: squared error on flight delays; `H1` to `H3`: 0-1 error on simulated HIGGS data; 700, 1,000 and 5,000 rows) and of 28,800 comparisons in 96 settings: estimate, variance within a fold, reading, reference value of the target and its standard error | `b6f9ac0d5114697104fb26e19fef9174abf111f92a617ed0112684fce3fe30a3` |
| `xu2026_same_data.json` | three designs with 3,000, 3,000 and 5,000 paired replications: covered targets, targets below and above the interval, mean and variance of the lengths; five sizes of a signal with 10,000 replications each; four published coverages | `1263f33cc841f54094090b42e59893262616e0b8ede8a921ae931984146bec60` |
| `two_worlds.json` | margins, training paths and coverages of 4,000 runs in each of two populations | `e3992100f3d52f380dfdf2094d2c10de655fdbc8059317e8e5e3a833f74fc053` |

- `adaptive_vs_preset` compares one or two rounds of two extra fits. The adaptive rule uses the first fit to
  choose the second deletion in each round. The preset rule fixes both in advance. The main columns use
  the 97.5th normal percentile and clip the covariance estimate to [0, 1.6875 D] for five folds.
  `paired_se_pp` is the sample standard deviation of the paired differences in coverage indicators divided
  by the square root of the number of pairs, in percentage points. The means weight settings equally.
  The root mean squared error (RMSE) and median absolute error are relative to the reference covariance C.
- `repeated_rounds` counts 700 runs per setting. 300 others served to choose between ways to build the interval. The true
  error is measured on 4,000 to 12,000 rows that no model was trained on. The coverage is corrected for the noise of this
  measurement, so it is not a multiple of 1/700.
- `one_pair_hits` counts the intervals of all ten choices of the pair, so its denominator is ten times `repetitions`.
- `tag` is the group of data sets that `leave_one_group_out` leaves out together. `family` merges related tags:
  Higgs with its quadratic features, both versions of the credit data, both label sets of CIFAR-100, both MAGIC tables.
- Widths and scores are relative to an interval with the true variance. The score is that of a 95% interval,
  with the penalty 2 / 0.05 for every unit by which the target is missed.
- For the tabular settings the interval is built for the logarithm of the risk. Its score is taken on that scale, its
  width on the scale of the risk.

## Definitions

- **Target.** The average risk of the K fold models. `refit`, `final_model` and `refit_same_*` columns count how
  often the same interval covers the risk of one model trained on all rows.
- **Preprocessing.** Scaling, vocabularies, weights and step sizes are learned from the training rows of each
  model, in every fold and in every refit. A tuned penalty is tuned inside each training set.
- **Training cost** (`runs`). One complete five-fold cross-validation, the ordinary one included, is one run.
- **Interval.** `C` is clipped to its range as in the package, from 0 to `mu_bound(K, b) * D`.
- **Added feature.** Every value of the new column is drawn independently, with replacement. With `--split-pool`
  the rows that supply this column and all preprocessing are disjoint from the rows that are drawn and scored.

## Seeds and options

- `--seed` is 2027 by default. Replicate `r` of a cell has its own generator, derived from the seed, the
  name of the cell and `r`. Results do not depend on `--jobs`, and a longer run begins with the replicates
  of a shorter one.
- `--replicates` changes the number of data sets per cell, `--out` the directory (default `results`).
- One thread per process is used. Use `--jobs` for more processes.
- A dataset that is not available is reported as `FAILED`, the other cells still run, and the exit code
  is 1. `--download` fetches the public files that are missing.
- The supplementary scripts were written for this repository, so their random streams differ from those of
  the recorded runs; numbers agree with the summaries in `docs/` within Monte Carlo error and not digit by digit.

## What `--full` leaves out

| Script | Covered | Not covered |
|---|---|---|
| `fig2_one_number_curve` | nine Gaussian populations; 17 tables with a linear kernel; 6 tables with Gaussian and Laplace kernels | spline, random-feature and neural-tangent kernels |
| `tab2_matched_cost` | seven settings, thirteen intervals | group jackknife and bootstrap refits; measured training times |
| `tab3_against_chance` | centroid, ridge and linear discriminant classifiers on Gaussian, tabular, image and text features (143 settings); logistic regression with a factor from the fit (16 settings) | IMDB and a second set of language-model features; Fashion-MNIST, for which MNIST is used; twenty folds; the grid of fourteen learners |
| `added_feature` | Gaussian features and 13 public tables, least squares and ridge | six of the 19 tables; samples in which least squares is not determined are skipped |
| `suite_96cells_and_probes --part deployed` | 94 of the 96 five-fold cells and 32 ten-fold cells | the two cells with ten-class ridge on CIFAR-100; the ratio r/n is reported for ridge only |
| `suite_96cells_and_probes --part networks` | 18 simulated settings and the settings on five public tables | Fashion-MNIST |
| `suite_96cells_and_probes --part leaderboard` | Spambase, Taiwan credit (n = 400 and 1,600), Crop mapping | Fashion-MNIST |
| `finetune_two_folds` | five settings on SST-2 and AG News, plain Adam | ten folds, DistilBERT |
| `memorizing_networks` | lookup rule with equal and power-law type frequencies; eight settings of wide networks | lookup and networks on SST-2, AG News and public tables; deletion refits of the networks |
| `figA_disagreement` | least squares with normal and +-1 noise, 0-1 loss without signal | 0-1 loss with signal |
| `figA_cost` | the thirteen intervals of `tab2_matched_cost`, by counted runs | placement of the closed form by measured time |

In the public-table settings with weight decay, the decay uses the average step size of the K folds, because
the package takes one optimiser for all folds. For an added feature, the variance is bounded from below by `D`.

`cifar100_vit` and `newsgroups_embedding` are read from prepared arrays only. Without them their cells
fail and the others are unaffected.

## Data

```bash
python -m reproduce.datasets list
python -m reproduce.datasets check
python -m reproduce.datasets fetch spambase magic
```

`DATA_DIR` (default `./data`) receives downloads. `DATA_CACHE_DIR` lists existing directories that are searched
first and never written to. Files are accepted only if name and SHA-256 agree with this list. Files without
an address are arrays prepared from the public source. Entries without any file are fetched by the OpenML
client, or generated in memory, and have no registered hash. No data set is part of this repository.
[data_licences.md](data_licences.md) lists the publisher and the terms of every data set.

| Dataset | File | SHA-256 | Source |
|---|---|---|---|
| `newsgroups` | `news.tar.gz` | `8f1b2514ca22a5ade8fbb9cfa5727df95fa587f4c87b786e15c759fa66d95610` | [download](https://ndownloader.figshare.com/files/5975967) |
| `newsgroups` | `news.npy` | `905d7bf9b19336ff51a7ef107ecac4349d434698970f8476b6677ecf4c4e1876` | prepared array |
| `newsgroups` | `newsY.npy` | `f41fa7b52d79b818efd7b28f0354f135c84dff1795b86d0b4a5248f11cd69789` | prepared array |
| `blog_feedback` | `304.zip` | `1ba74e5ad920f7cd037502b2968581cc695146a226a73eff52fe8ad875ed4bcf` | [download](https://archive.ics.uci.edu/static/public/304/blogfeedback.zip) |
| `blog_feedback` | `blog.npz` | `0feed0b6d609ed738b4a70685ae4117ab30e82516b430f5eaca0f7cf3d5a245c` | prepared array |
| `cifar100` | `cifar.tgz` | `85cd44d02ba6437773c5bbd22e183051d648de2e7d6b014e1ef29b855ba677a7` | [download](https://www.cs.toronto.edu/~kriz/cifar-100-python.tar.gz) |
| `cifar100` | `cifar100_resnet50.npy` | `05acd6597034d2df82bfb77d3544895a3a87e903dac241f0a76aa7f6de2db28a` | prepared array |
| `cifar100` | `coarse.npy` | `8f82fee32ea2f5f56933c623094a40d2441bd750ae3454713534ae7270f8c3d1` | prepared array |
| `communities_crime` | `183.zip` | `f0dcda420cdecc4dcf58939f6e6e637969d14ac8f95da1abde495088714c5038` | [download](https://archive.ics.uci.edu/static/public/183/communities+and+crime.zip) |
| `communities_crime` | `crime.npz` | `e60b888f5d3ee277174d0825155a5975c93690c96852169f529d99005302f663` | prepared array |
| `crop_mapping` | `525.zip` | `6068727400df7cc12b397d572c9293220cba2515aed6d7573f40cf009a571c3a` | [download](https://archive.ics.uci.edu/static/public/525/crop+mapping+using+fused+optical+radar+data+set.zip) |
| `crop_mapping` | `crop.npz` | `56553c36a286f19e7a428757953f5d99b1b2d0195a90c2d5a7c851729d03ee48` | prepared array |
| `diabetes130` | `uci296.zip` | `f82ac129da2ddd2299391ff6fbae3a6a58b3edcf59ac9d7bd480c00fe453112a` | [download](https://archive.ics.uci.edu/static/public/296/diabetes+130-us+hospitals+for+years+1999-2008.zip) |
| `diabetes130` | `hospital.npy` | `c58433a7e3eb48058c8797abb370d50535960c908de8e1bec585ff9f030ee41e` | prepared array |
| `diabetes130` | `hospitalY.npy` | `04d3f8db022b3a40819c9ab7ceb148ab7e513a0b3408eda58415fad85d43d12c` | prepared array |
| `give_me_some_credit` | `46929.arff` | `92c897782a049feef5de124c1e5b82a61ed9373aa7e78565f03aea3aa3be21da` | [download](https://openml.org/data/v1/download/22125240/GiveMeSomeCredit.arff) |
| `give_me_some_credit` | `credit.npy` | `ebac711a6c9120a66dc110c88159b6183c30e45ea7d37fd1128ec55c7c3a5064` | prepared array |
| `give_me_some_credit` | `creditY.npy` | `b7f28876cb9a0f3ae87d43bc229c766dbc9522f4018250f3f27a498acfd47ad9` | prepared array |
| `golub` | `1104.arff` | `b10d7bfd33b8b881cbf3a1a30ea3d8ebeb0fa39d741f35b6d82d59daa5fa5ed7` | [download](https://openml.org/data/v1/download/53987/leukemia.arff) |
| `golub` | `golub.npy` | `94c3e273dbd2e482f4084ef63f06a8398c9e7c005765b2bdee543ce0215b52df` | prepared array |
| `golub` | `golubY.npy` | `e1d064433a77e9fa7ad7ba9640ff2180c05f3c765632874ef15ab165def1bbaf` | prepared array |
| `higgs` | `higgs.npz` | `96def2eb46e33810ef9e821a5b537913bd9bbfb94aca79a0e853661a7cbd8669` | prepared array |
| `power_plant` | `294.zip` | `cc7b2a4977c0a44e8221c91d9a7e5746b3c68186cff7e5c61c70af6432b98c7a` | [download](https://archive.ics.uci.edu/static/public/294/combined+cycle+power+plant.zip) |
| `power_plant` | `power.npz` | `82e1bf8fe5fd289290c443ef5c20228efffccbebc14ef6672a14d5db2b55d5ad` | prepared array |
| `riboflavin` | `ribo.RData` | `ff5c2257a46367992cfb329041ffb5fef77663761811fef8c55043c274d8d2c5` | [download](https://raw.githubusercontent.com/cran/hdi/master/data/riboflavin.RData) |
| `riboflavin` | `ribo.npz` | `fc219b44e00b6ae44295c9062b8996fd8f6da575c5d6b877b288c49223c88480` | prepared array |
| `superconductivity` | `464.zip` | `87f4490d73390ff94ee01dbf0d7d32abc80b22f2c803d471765cfc46a9f6371e` | [download](https://archive.ics.uci.edu/static/public/464/superconductivty+data.zip) |
| `superconductivity` | `super.npz` | `aab25829bc70a6a82e942c6c09f6a05ed9ee1267fd6d1b1c28397426450873b2` | prepared array |
| `tcga_rnaseq` | `rna.zip` | `06bbb28393ed85b4365f461f20ad75996f2579af4a047945c038ec27386e3bfb` | [download](https://archive.ics.uci.edu/static/public/401/gene+expression+cancer+rna+seq.zip) |
| `tcga_rnaseq` | `rna.npz` | `2f9045149f47e1ddb35fb806032c9511b875698c19ecfb34bbe9b4b99e5714a8` | prepared array |
| `taiwan_credit` | `credit.npz` | `0234a13662a023202c2da66ba13df8ac08da2b573e39b6565ca8da202720800c` | prepared array |
| `har` | `har.zip` | `c00b803081a5c797cd5e4b83700a9810b38d53d9d84e01917e090e1fdbc81031` | [download](https://archive.ics.uci.edu/static/public/240/human+activity+recognition+using+smartphones.zip) |
| `har` | `har.npy` | `7acc7bc7809223435a5c7c9410578296592913367e99820760e204d23b783c11` | prepared array |
| `har` | `harY.npy` | `f349eb334c6a9869f7b49a0f8bacd089cd1156c6f2f54a909db741ce7016b6a6` | prepared array |
| `adult` | `adult.npz` | `6c32372ff958bea5ae0e620f3785ef9156dd0d337373adc757dd603e51ea6dff` | prepared array |
| `bank_marketing` | `bank.npz` | `ad0d6cefc0312fddafac5fde4389d9d9f90a3b6b41573c8107c22421ef56b883` | prepared array |
| `colon` | `colon.bz2` | `724d7291efb9a833b8407442a27f70f64beeb86c107d7b3ce98e8c48fe878867` | [download](https://www.csie.ntu.edu.tw/~cjlin/libsvmtools/datasets/binary/colon-cancer.bz2) |
| `colon` | `colonX.npy` | `3154361efe19d47eadb84af5a9da598d6cb30edd210f1a1285d55a762e885601` | prepared array |
| `colon` | `colonY.npy` | `893f6513045f53faf293f8323784f484e09de73aebb552021bde2bcc3b00937e` | prepared array |
| `flight_delays` | `air.arff` | `c7683a90b40c2cabb1ddc950413da8efa231c058327b8c95511c40af13516c14` | [download](https://openml.org/data/v1/download/66526/airlines.arff) |
| `flight_delays` | `airX.npy` | `1ff5fb8d77cb6735caf420a64b94337ff6f291606afb0557b045aa0d1873175a` | prepared array |
| `flight_delays` | `airY.npy` | `bc374a7eb1f210dcfa901cf42b5ca691aaf7eb4abedbc9a4e0681bc7ea364341` | prepared array |
| `gisette` | `gisette.zip` | `430bb631b3e494659f13763c117f06f5aa8a269b0d8e13ccf5b71d95303f3808` | [download](https://archive.ics.uci.edu/static/public/170/gisette.zip) |
| `gisette` | `gisetteX.npy` | `2fce108095cadefa04701cf539628a5a00ac8695488f701222eb7855b2bf5641` | prepared array |
| `gisette` | `gisetteY.npy` | `8221af687eb1e4cf4c281c51394cc1381f6192e8904b82374e2838aeba3f60d4` | prepared array |
| `magic` | `magic.zip` | `252e0a78333c108d0ea54537b61154aa781e95a15675e65ddf9b76993617191d` | [download](https://archive.ics.uci.edu/static/public/159/magic+gamma+telescope.zip) |
| `magic` | `magicX.npy` | `194e8c0d0da809b83388e8759d602abc81b048288bb15329a20d528c0cabd2cc` | prepared array |
| `magic` | `magicY.npy` | `559918155498ca37fbccabf367e99ebdb4033efb8c8afc0d7b507193205b86ac` | prepared array |
| `spambase` | `spam.zip` | `813ac1df8effac70463c09c9c4b11e8803eefcab54771af66150852bcdcd1636` | [download](https://archive.ics.uci.edu/static/public/94/spambase.zip) |
| `spambase` | `spamX.npy` | `2581398f37c86574db35ac68a234c9079cdef3c1d4d5de1c463402745ea11727` | prepared array |
| `spambase` | `spamY.npy` | `9ab85c497ec1a2bf05eaba4fe983650baacfa86e49d17feb7ee61437a2c8dc23` | prepared array |
| `bike_sharing` | `275.zip` | `b70182d0d0508e9abbb79306ce5c0cec34869000f8220175ac83d11dbe845401` | [download](https://archive.ics.uci.edu/static/public/275/bike+sharing+dataset.zip) |
| `bike_sharing` | `bike.npz` | `c086c1d8707f51b103a0a0255e5e8bb5ffd2ff9816aba31f2884627246780b26` | prepared array |
| `mnist` | `mnist.npz` | `731c5ac602752760c8e48fbffcf8c3b850d9dc2a2aedcf2cc48468fc17b673d1` | [download](https://storage.googleapis.com/tensorflow/tf-keras-datasets/mnist.npz) |
| `mnist` | `mnist.npy` | `196f0086b8166e645e7be174d2e2c2502eed1565ecc5cc5599dc6c0a68bdfe03` | prepared array |
| `mnist` | `mnistY.npy` | `69f4a12fe1c3f03535904679d269c8095750dc2a37c1213f573adf59a666b323` | prepared array |
| `wine_quality` | `186.zip` | `3ed56667f4b828242bd732d7d1dd7f2861e54432239d7fa63877014cbb0304d4` | [download](https://archive.ics.uci.edu/static/public/186/wine+quality.zip) |
| `wine_quality` | `wine.npz` | `fb195f1324122c26c5cb251e14ca4bb773875250111e3d77b04f27a8a062f973` | prepared array |
| `isotropic_gaussian` | none | none | generated in memory |
| `higgs_quadratic` | `higgs2.npz` | `83d049ab573844e97eff8d1ae0b78c2523106ceebcb0c16b01215e5abae2b091` | prepared array |
| `taiwan_credit_rare` | `credit05.npz` | `ca0e25cb2ce8a1546ffcdd79a392b7b3fc37d78293f1564d4bbe9eec6c4f9359` | prepared array |
| `magic_quadratic` | `magic.zip` | `252e0a78333c108d0ea54537b61154aa781e95a15675e65ddf9b76993617191d` | [download](https://archive.ics.uci.edu/static/public/159/magic+gamma+telescope.zip) |
| `magic_quadratic` | `polyX.npy` | `c78a3c58f4396c49a24534f66aaf108f80c3fefd8ea5b03985e4e1f856f1037b` | prepared array |
| `magic_quadratic` | `polyY.npy` | `559918155498ca37fbccabf367e99ebdb4033efb8c8afc0d7b507193205b86ac` | prepared array |
| `crop_mapping_flipped` | `525.zip` | `6068727400df7cc12b397d572c9293220cba2515aed6d7573f40cf009a571c3a` | [download](https://archive.ics.uci.edu/static/public/525/crop+mapping+using+fused+optical+radar+data+set.zip) |
| `crop_mapping_flipped` | `cropX.npy` | `4839e6cb0dd385acb8fee0f1dcea66b5c993b88884a58e8f71841c3a967ac85c` | prepared array |
| `crop_mapping_flipped` | `cropY.npy` | `d5aeb95c0c7ec52ae8773b3435a2ef48f41f70d8cc863bcc43cbc0e3f678b310` | prepared array |
| `cifar100_vit` | `vitX.npy` | `154e831ad6edd13f3991e9830db5d6c93faf49f513e74069df1d925105fa797f` | prepared array |
| `cifar100_vit` | `vitY.npy` | `41029b9f70a79ffd6356ecfb7cbc0969462e9c50386d3be8b0ad81445963b59c` | prepared array |
| `newsgroups_embedding` | `textX.npy` | `67684e0f74ba657271612b686c007b44453c721ca9f63c66d90dc44aa7cace48` | prepared array |
| `newsgroups_embedding` | `textY.npy` | `f41fa7b52d79b818efd7b28f0354f135c84dff1795b86d0b4a5248f11cd69789` | prepared array |
