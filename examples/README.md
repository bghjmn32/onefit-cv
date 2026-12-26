# Examples

Run them from a checkout, for example `python examples/one_more_fit.py`. They take seconds and need no download, except
for `reread_openml.py`. Those with a notebook have the same code and text in it, with the printed results.

**Two learners**

| Script | Question |
|---|---|
| [one_more_fit.py](one_more_fit.py), [notebook](one_more_fit.ipynb) | What does `onefit_bar` compute from one more fit of each learner? |
| [compare_boosted_trees.py](compare_boosted_trees.py), [notebook](compare_boosted_trees.ipynb) | Which of two settings of boosted trees is better? |
| [reread_openml.py](reread_openml.py) | How sure is a comparison of two archived runs of OpenML? It downloads their predictions |

**One learner**

| Script | Question |
|---|---|
| [repeated_cross_validation.py](repeated_cross_validation.py), [notebook](repeated_cross_validation.ipynb) | What do ten rounds of cross-validation say about the error bar? |
| [all_fits_at_once.py](all_fits_at_once.py), [notebook](all_fits_at_once.ipynb) | What if all models have to be trained at the same time? |
| [grouped_patients.py](grouped_patients.py), [notebook](grouped_patients.ipynb) | What changes if there are several rows per patient? |
| [custom_training_function.py](custom_training_function.py), [notebook](custom_training_function.ipynb) | How do I pass my own training code? |
| [audit_old_predictions.py](audit_old_predictions.py), [notebook](audit_old_predictions.ipynb) | What can be said from a file of old predictions? |

**Networks**, with PyTorch

| Script | Question |
|---|---|
| [torch_1_black_box.py](torch_1_black_box.py) | What does my own training loop need for an error bar? |
| [torch_2_streaming.py](torch_2_streaming.py) | Can the error bar be read while the networks train? |
| [torch_3_trainer.py](torch_3_trainer.py) | How do I wrap a Hugging Face `Trainer`? |

**The layer below**, described in the [research guide](../docs/RESEARCH_GUIDE.md)

| Script | Question |
|---|---|
| [01_ridge_one_number.py](01_ridge_one_number.py) | How much of the variance does one number of a ridge fit give back? |
| [02_test_against_chance.py](02_test_against_chance.py) | Is the accuracy better than chance? |
| [03_nested_feature_addition.py](03_nested_feature_addition.py) | Does one more feature help? |
| [04_pytorch_two_fold_probe.py](04_pytorch_two_fold_probe.py) | What does one pair of folds say about the covariance? With PyTorch |
| [05_blackbox_two_extra_fits.py](05_blackbox_two_extra_fits.py) | How is an interval built from two more fits? |
| [06_streaming_two_fold_probe.py](06_streaming_two_fold_probe.py) | Can that covariance be read without checkpoints? With PyTorch |

Longer workflows, each with a known answer to check it against, are in [tutorials](../tutorials/README.md).

Two files are tools: `make_notebooks.py` writes the notebooks, and `readme_figure.py` prints the table and draws the figure
of [One model](../docs/ONE_MODEL.md).
