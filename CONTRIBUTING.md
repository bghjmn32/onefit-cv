# Contributing

Bug reports, simulations in which an interval misses too often, and new learners are welcome.

## Set up

```bash
python -m venv .venv
source .venv/bin/activate          # Windows: .venv\Scripts\activate
pip install torch --index-url https://download.pytorch.org/whl/cpu   # optional, for the network tests
pip install -e ".[dev]"
pip install lightgbm xgboost catboost   # optional, for tests/test_boosting_libraries.py
pip install pre-commit && pre-commit install   # optional, runs ruff on every commit
```

## Before you open a pull request

```bash
ruff check .
python -m pytest                              # everything, ten to thirty minutes on one core
python -m pytest -n 4 --dist worksteal        # the same with four processes
python -m pytest -m "not slow"                # without the slowest checks
python -m pytest tests/test_cross_val_ci.py   # the front layer alone, about a minute
python examples/make_notebooks.py             # after a change to an example or to a printed text
```

On every push GitHub Actions runs `ruff`, the tests on Python 3.10 to 3.14 and with the oldest supported versions of
numpy, scipy and scikit-learn, and the first example of the README in an empty environment. Two longer workflows are
started by hand, on the page "Actions" or with `gh workflow run`: `extended.yml` installs the package in an empty environment on
Linux, macOS and Windows, runs the tests on macOS and Windows but for the slowest, every example, and the small size of
every reproduction script that needs no download, `lean.yml` compiles the Lean library.

## Where things are

| Path | Content |
|---|---|
| `src/cvtrace/_ci.py`, `_compare.py`, `_audit.py`, `cli.py` | what most users call: inputs, printed results, warnings |
| `src/cvtrace/_engine.py`, `_splits.py`, `_scoring.py`, `_formulas.py` | how a call becomes folds, losses, deletions and extra fits |
| `src/cvtrace/_fold_scores.py`, `metrics.py`, `echo_metric.py` | the same for scores of a whole fold, such as AUC and F1 |
| `src/cvtrace/torch/` | training scripts for PyTorch and Hugging Face |
| `src/cvtrace/core.py`, `echo.py`, `swap.py`, `onefit.py`, `size.py`, `bridge.py`, `paired_score.py`, `cvprobe.py`, `models/` | the statistics; every function cites its theorem |
| `tests/` | one file per module; formulas are compared with real refits |
| `reproduce/` | the tables and figures, each with a command |

## Common additions

**A score.** Add a `Scoring` to `_scoring.py` if it is an average of one value per row, or a smooth function
of such an average. Test that the score equals that of `cross_val_score` and that the interval by formula equals
the one from refits. A score of a whole fold, such as the area under the ROC curve, is a class in `metrics.py` that
gives every row its share, and a name in `_fold_scores.py`.

**A learner with a formula.** Add it to `_formulas.py`. It has to give the predictions of a fold model without any one of
its training rows. The test compares them with real refits, to rounding error.

**A default.** Defaults decide what most people report. Please show the coverage before and after with
`python -m reproduce.interface_coverage --full`.

## Making a release

1. Set `__version__` in `src/cvtrace/__init__.py`, and give the heading of [CHANGELOG.md](CHANGELOG.md) the same number
   and the date. The number is written nowhere else, and a test compares the two.
2. Start `extended.yml` and `lean.yml` on this commit. Wait until they and the tests of the push have passed.
3. Tag the commit with `v` and the number, push the tag, and make a release on GitHub with the text of the changelog.

## Rules for numbers and texts

- A coverage, a factor or a running time appears in the documentation only with the command that produces it.
- State what was measured and under which conditions. Avoid words such as "guaranteed" and "exact" for
  statements that hold in large samples.
- New public names go into `_HOME` and into the `TYPE_CHECKING` block of `src/cvtrace/__init__.py`. A test compares
  the two.
- Error messages name the argument and say what to change.
