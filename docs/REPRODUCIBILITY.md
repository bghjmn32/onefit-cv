# Benchmarks and datasets

Options, conventions and data of the repeated-sampling benchmarks. The commands that rebuild each
figure and table are in [`reproduce/README.md`](../reproduce/README.md). The implementation lives in
`reproduce/`. Every `python -m benchmarks.<name>` command below keeps working and runs
the same code; `reproduce.tables` and `reproduce.paired_power` are the direct names.

## Commands

Run the coverage, budget and scaling tables and the paired-power study separately. Downloads
cover datasets with public recipes. The two prepared feature variants described below must
already be available for complete tables.

```bash
python -m benchmarks.reproduce_tables --preset paper --jobs 16 --download
python -m benchmarks.reproduce_paired_power --preset paper --jobs 16 --download
```

A quick check on two small datasets:

```bash
python -m benchmarks.reproduce_tables --preset smoke --download
python -m benchmarks.reproduce_paired_power --preset smoke --scenario null gaussian
```

| Command | Output |
|---|---|
| `reproduce_tables --table coverage` | coverage and width of intervals built from the K fold fits |
| `reproduce_tables --table budget` | comparison with methods that refit many times |
| `reproduce_tables --table scaling` | K in {2, 5, 10} and n from 100 to 10,000 |
| `reproduce_paired_power` | type I error (null scenario), power (alternatives) and non-coverage of the comparison of two learners |

Useful options are `--datasets`, `--models`, `--max-n`, `--replicates`, `--max-pool` (evaluate
risks on a random part of the held-out cases), `--hybrid` (elastic net with every uncertified point
refitted) and `--preprocessing`. Results go to `results/<table>.csv`. Finished cells are stored in
`results/cells` and reused only if the source code, the data, the model settings, the options and the
library versions are unchanged. Cell files are an internal Python cache. They can contain
`NaN` and `Infinity` for missing values or unbounded intervals. For strict JSON output
of the standard numerical fields use `CVTraceResult.summary()`. Unknown filter names and empty selections stop before any
benchmark runs. In paired comparisons, `--datasets` restricts the real scenario and requires
that scenario to be selected. `--models ridge` includes all comparisons and
`--models mirrored_ridge` selects the null scenario.

- **Point estimates.** In both scripts, `mean_cv_estimate` averages the main K-fold estimate
  over replicates. It is shared across methods. Each method's own endpoints determine
  its coverage and width, including methods that resample and use a different centre.
- **Preprocessing.** Features are standardised with the mean and standard deviation of each training
  fold. Indicator columns reach the model unchanged except in row-normalised cells,
  where all columns participate in rescaling. A rare standardised indicator in Adult
  can otherwise exceed the entire row norm. The rows `cvtrace_expected_risk` need a fixed
  feature space and are written only without fold standardisation. `--preprocessing pool` keeps the features as
  standardised once with the whole pool, the setting of a fixed feature space. The fixed feature maps
  of the scaling table are always of the second kind. Prepared arrays that were truncated at the pool
  level stay truncated.
- **Randomness.** The sample, the initial weights, the deletions and every reference method have
  their own random stream, so results do not depend on `--jobs`, and `--max-pool` changes only the
  measured target.
- **Target.** `n` cases are drawn without replacement and the risks of the K models of that very run
  are computed on m of the cases left out. This finite pool makes the complement dependent
  on the draw. Using all of it adds no conditional subsampling noise. `coverage` scores the
  original interval. The other columns are sensitivity calculations under an independent-holdout
  approximation. `coverage_holdout` uses D/m only for the average CV fit.
  `coverage_holdout_shared` uses the sample variance of each target's own per-case losses
  divided by m, averaging the relevant fits within each case first. For selection, the widening
  is heuristic. Each endpoint moves outward by the increase in its distance from the estimate
  after adding 1.96² times the variance in quadrature. Zero noise preserves both endpoints.
- **Names.** `cvtrace_analytic_*` makes no extra fit, `cvtrace_hybrid_*` and `cvtrace_subsample_*` do;
  `base_fits` and `extra_fits` count them. The strict and the hybrid elastic net are separate rows.
- **Validity.** `valid_fraction` counts replicates with a usable variance; an invalid one counts as a
  miss. `bounded_fraction` counts finite intervals.

Golub, Colon and Riboflavin leave so few held-out cases that their coverage says little about the
risk on new data; read `coverage_holdout_shared` for them.

## Datasets

```bash
python -m benchmarks.datasets list           # the registry
python -m benchmarks.datasets check          # what is available locally
python -m benchmarks.datasets fetch wine_quality har
```

| Environment variable | Meaning |
|---|---|
| `DATA_DIR` | where downloads and prepared arrays are written; default `./data` |
| `DATA_CACHE_DIR` | existing directories to search first, separated by `:` (`;` on Windows); never written to |

Cached files are recognised by name and SHA-256, at any depth, so an existing collection of `.npz`,
`.npy` or raw archives can be used without a new download. Downloads are checked against the
registered SHA-256. The default `load(..., fresh=True)` rechecks file contents and listings.
With `fresh=False` the process may reuse stale listings and digests based on path, size and
modification time. Locally built arrays have a fingerprint but no registered reference hash.
Datasets obtained through the OpenML client and the two variants marked below
cannot be verified against a raw file in this way. An existing `DATA_DIR/openml`
directory can contain only part of the cache. The client may request missing files
even without `--download`. Before working offline, prepare each required dataset
and verify its status with `python -m benchmarks.datasets check`.

| Key | Dataset | Task | Cases | Features | Source |
|---|---|---|--:|--:|---|
| `newsgroups` | 20 Newsgroups | classification | 18,846 | 800 | figshare |
| `blog_feedback` | BlogFeedback | regression | 52,397 | 280 | UCI |
| `cifar100` | CIFAR-100 | classification | 60,000 | 2,048 | U. Toronto |
| `communities_crime` | Communities and Crime | regression | 1,994 | 99 | UCI |
| `crop_mapping` | Crop Mapping (Winnipeg) | classification | 86,279 | 174 | UCI |
| `diabetes130` | Diabetes 130-US Hospitals | classification | 71,518 | 168 | UCI |
| `give_me_some_credit` | Give Me Some Credit | classification | 150,000 | 68 | OpenML |
| `golub` | Golub Leukemia | classification | 72 | 7,129 | OpenML |
| `higgs` | Higgs | classification | 98,050 | 28 | OpenML |
| `power_plant` | Combined Cycle Power Plant | regression | 9,568 | 4 | UCI |
| `riboflavin` | Riboflavin | regression | 71 | 4,088 | R package hdi |
| `superconductivity` | Superconductivity | regression | 21,263 | 81 | UCI |
| `tcga_rnaseq` | TCGA Pan-Cancer RNA-Seq | classification | 801 | 20,531 | UCI |
| `taiwan_credit` | Default of Credit Card Clients (Taiwan) | classification | 30,000 | 276 | OpenML |
| `har` | UCI Human Activity Recognition | classification | 10,299 | 561 | UCI |
| `adult` | Adult Census Income | classification | 48,842 | 108 | OpenML |
| `bank_marketing` | Bank Marketing | classification | 45,211 | 51 | OpenML |
| `colon` | Colon Tumor | classification | 62 | 2,000 | LIBSVM |
| `flight_delays` | Airlines Flight Delays | classification | 539,383 | 614 | OpenML |
| `gisette` | Gisette | classification | 7,000 | 5,000 | UCI |
| `magic` | MAGIC Gamma Telescope | classification | 19,020 | 10 | UCI |
| `spambase` | Spambase | classification | 4,601 | 57 | UCI |
| `bike_sharing` | Bike Sharing (hourly) | regression | 17,379 | 12 | UCI |
| `mnist` | MNIST | classification | 20,000 | 696 | Keras mirror |
| `wine_quality` | Wine Quality | regression | 6,497 | 11 | UCI |

Variants used in some cells: `higgs_quadratic` and `magic_quadratic` (squares and products added),
`taiwan_credit_rare` (5% positives), `crop_mapping_flipped` (5% of labels flipped), `cifar100_vit`
(ViT-B/16 features), `newsgroups_embedding` (sentence embeddings) and `isotropic_gaussian`
(synthetic). The ViT and sentence embeddings are read from prepared arrays, and no recipe is included
for them; the benchmark reports them as unavailable when the arrays are absent, so the tables cannot
be rebuilt completely from downloads alone.

Preparation needs `pip install ".[riboflavin]"` for Riboflavin (R data file) and
`pip install ".[features]"` for CIFAR-100 (ResNet-50 features). Higgs and MAGIC are simulated by
their original authors. Golub, Colon and Riboflavin have at most 72 cases, so their pools are small.
Please cite the original source of every dataset you use.

## Tests

```bash
python -m pytest
```

The suite checks the identities behind the estimator: a predictor that ignores its training data has
C = 0; the ridge, nearest-neighbour and one-step network formulas equal brute-force refits; the
trace is unbiased at training size L−1, by full enumeration; μ_{K,b} matches its rational values.
`tests/test_zero_retrain_sentinel.py` instruments solver calls for the native core learners
and requires exactly K of them with the default analytic settings.
Separate PyTorch tests verify `cvprobe` trajectories, diagnostic and deletion refits,
and public-record accounting.
The PyTorch tests skip cleanly when the optional dependency is absent.
Tests on real data run when `DATA_CACHE_DIR` is set.

## License

MIT, see `LICENSE`. The datasets keep their own licences, see [data_licences.md](../reproduce/data_licences.md).
