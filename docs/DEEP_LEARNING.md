# Error bars for cross-validated networks

K-fold cross-validation trains K networks and averages their held-out losses. The usual error bar
divides the standard deviation of the losses by the square root of `n`, as if the folds were
independent. They are not: each model is trained on the rows that the others are tested on. The more
closely a network fits its training rows, the more this matters. `cvtrace.torch` measures the missing
part with the training code you already have.

```bash
pip install ".[torch]"     # in a source checkout
```

## Two extra fits: any training code

```python
from cvtrace.torch import DropRows, cross_val_ci

def train_fn(train_idx, seed):
    model = Net()
    loader = DataLoader(DropRows(data, train_idx), batch_size=32, shuffle=True)   # not Subset
    ...                                                                           # your training loop
    return lambda idx: loss_per_row(model, idx)                                   # shape (len(idx),)

print(cross_val_ci(train_fn, n=len(data)))
```

This is the output for a convolutional network with batch normalisation and early stopping, on 400 noisy
images of digits ([`examples/torch_1_black_box.py`](../examples/torch_1_black_box.py)):

```text
loss 0.267, 95% interval [0.222, 0.311]  (5-fold cross-validation, 400 rows)
  usual error bar  [0.230, 0.303]: too short, by a factor of 1.21
  models trained   5 for the folds and 2 extra to measure what the usual bar leaves out
  about            the average of the 5 fold models on new data, not the model refitted on all rows
```

Five models are trained as always. Then a few training rows are left out of one of them, and the losses
that change most decide which rows are left out of a second one. The two changes show the covariance
between the folds. The result is the `CrossValCI` of the [user guide](USER_GUIDE.md#read-the-printout), with one
more thing to look at: `result.noise_sd`, 0.53 here. Below 0.6 the length is close to what it should be.

`eval_fn` may return any number per row. If it returns which rows are right, as booleans, the average is the accuracy:
write `cross_val_ci(train_fn, n, metric="accuracy")`, and the printout says so.

**If training cannot be repeated with the same batches**, or all jobs must start at the same time, use
`cross_val_ci(train_fn, n, extra_fits=1)`. One more model is trained with a seed of its own and holds out a new fold, so
`DropRows` is not needed. The interval errs on the long side. If you have already repeated the whole
cross-validation, or used other random splits, put the losses and the folds into two tables and call
[`swap_bar`](API_REFERENCE.md#swap_bar-repeated-cross-validation-or-one-more-fold): nothing has to be trained. With as many
rounds as folds or more the interval is close to the shortest possible one.

**If another seed gives another network**, as for deep networks on little data, use
`cross_val_ci(train_fn, n, extra_fits="seed")`. The first fold is trained once more with a new seed, every fit gets a
seed of its own, and all six can run together. The two networks of the first fold show how much of the losses is due to
the seed. That part does not tie the folds together, so it is subtracted from the longest interval. For ResNet-20 on
500 to 2,000 images of CIFAR-10 the interval had 1.26 to 1.35 times the usual length for the accuracy and 1.42 to 1.48
times for the log loss, where two extra fits gave the longest one, 1.64 times. `train_fn` must use the seed it is given
for everything that is random. If you start all networks from the same weights, start this one from them too. For runs
that already have several seeds per fold see the [user guide](USER_GUIDE.md#when-training-itself-is-random).

**What the interval is about.** The average risk of the K fold models on new data from the same source. It
does not describe the spread over new training sets, and a model trained on all rows can be better than
the fold models.

## Which route

| | `cross_val_ci`, also with `trainer_fit` | the same with `extra_fits=1` or `"seed"` | `StreamingProbe` |
|---|---|---|---|
| Use it if | the training code should stay as it is | two fits with the same seed do not agree, or nobody can wait for a second round. `"seed"` if the seed changes the losses about as much as other rows do | no other fit is possible, or two extra fits read too much noise |
| Length | short if the reading is precise | errs on the long side | short |
| Models trained for K = 5 | 7 | 6 | 5 |
| Training time for K = 5 | 1.4 times | 1.2 times | 2 to 4 times with one round, 4 to 7 times with two, more for tiny networks |
| Same seed and batches in two fits | needed | not needed | not needed |
| Memory while training | as usual | as usual | up to three times as much |
| Optimizer | any | any | `SGD`, `Adam`, `AdamW` |
| Batch normalisation | yes | yes | yes |
| Early stopping, best checkpoint, averaged weights, accumulated gradients | yes | yes | no, raises an error |
| Score | any, also right or wrong | any, also right or wrong | differentiable, otherwise it raises an error |
| `groups=` | yes | yes | no |

Start with two extra fits. If `noise_sd` is above 1, try `extra_fits=1`. It reads an upper limit with much less noise:
for a small network of scikit-learn its intervals had 1.22 to 1.51 times the usual length, those of two extra fits 1.41
to 1.65 times ([table](USER_GUIDE.md#what-an-extra-fit-buys)). Let `noise_sd` decide, not the interval.

The table [at the end](#does-it-cover) has the coverage of the first and the last column. That of `extra_fits=1` was
measured for the same small network, see the [user guide](USER_GUIDE.md#how-often-it-contains-the-truth).

## What two extra fits need

**Two fits with the same seed may differ only by the rows left out.** `cross_val_ci` sets the generators of
Python, NumPy and PyTorch before every call. That fixes the starting values and the shuffle. The rest is
up to `train_fn`:

| Instead of | write | because |
|---|---|---|
| `Subset(data, train_idx)` | `DropRows(data, train_idx)` | one row less gives another shuffle, and every batch gets new rows |
| `torch.randperm(len(train_idx))` | `for rows in masked_sampler(train_idx, 32, seed=seed)` | the same, for tensors and loops of your own |
| splitting `train_idx` for early stopping | `random_split(DropRows(data, train_idx), [0.9, 0.1])` | the split stays the same as well |
| `WeightedRandomSampler(w[train_idx], ...)` | `WeightedRandomSampler(w[train_idx.full], ...)` | `DropRows` keeps the length of the complete training set |
| `DropRows(data, train_idx)` with dropout or random augmentation | `DropRows(data, train_idx, weights=True)` and `(weight * loss).mean()` | in batches of one size the masks stay the same; `masked_sampler` has the same option |

The last line is not needed for a valid interval, but it pays: with dropout 0.5 it took the noise of the
reading from 1.51 to 0.63 in the table at the end of this page. With batch normalisation keep the
default, because the rows that fill the gaps would enter the statistics of the batch.

Everything learned from data belongs into `train_fn`: scaling, early stopping, the choice of
hyperparameters. `eval_fn` returns one loss per row, computed in eval mode.

**Is training repeatable?** Ask before the expensive run:

```python
from cvtrace.torch import refit_noise

print(refit_noise(train_fn, n=len(data)))    # trains the first fold model twice
```

It warns if two identical fits differ so much that this alone makes the reading noisy, `noise_sd` above 0.6. On a GPU,
ask for repeatable kernels first: `torch.use_deterministic_algorithms(True)`, `torch.backends.cudnn.benchmark = False`
and the environment variable `CUBLAS_WORKSPACE_CONFIG=:4096:8`. If that is too slow, use more extra fits,
`extra_fits=1`, or `StreamingProbe`, which compares no fits. All tests and tables of this package ran on a CPU. The
advice for GPUs follows the documentation of PyTorch and has not been measured.

**Other settings.** `cv=` takes one fold label per row, for instance from a stratified split. `groups=` keeps
the rows of a patient or a speaker together and counts groups as observations. If `n` is not a multiple of K, the
few rows left over train every model and are not scored. To compare two networks, train both in `train_fn` and
return the difference of their losses; the interval is then about the difference of their risks:

```python
def train_fn(train_idx, seed):
    a, b = fit(small, train_idx, seed), fit(large, train_idx, seed)
    return lambda idx: loss_per_row(a, idx) - loss_per_row(b, idx)
```

## Hugging Face `Trainer`

```python
from cvtrace.torch import cross_val_ci, trainer_fit

def make_trainer(train_dataset, seed):
    model = AutoModelForSequenceClassification.from_pretrained(name)
    args = TrainingArguments(tempfile.mkdtemp(), seed=seed, num_train_epochs=3)
    return Trainer(model, args, train_dataset=train_dataset, data_collator=collator)

print(cross_val_ci(trainer_fit(make_trainer, dataset), n=len(dataset)))
```

The `Trainer` is only trained and asked for predictions, so LoRA, `bf16`, gradient accumulation, schedules and
callbacks stay as they are. For early stopping, take the evaluation set out of `train_dataset` with
`random_split`. The default loss is the cross-entropy, or the squared error for float labels; `loss=` takes
another function of `(predictions, label_ids)`.

Most of these models use dropout. If the training loss is the cross-entropy, which ignores the label -100, let
the rows that are left out keep their place in the batch:

```python
trainer_fit(make_trainer, dataset, blank=lambda item: {**item, "labels": -100})
```

For the small transformer of
[`examples/torch_3_trainer.py`](../examples/torch_3_trainer.py), which runs with and without `transformers`, this
halved the noise of the reading.

**Lightning** needs no wrapper. Build the module and the `Trainer` inside of `train_fn`:

```python
def train_fn(train_idx, seed):
    model = Net()                                   # a LightningModule
    trainer = Trainer(max_epochs=5, logger=False, enable_checkpointing=False)
    trainer.fit(model, DataLoader(DropRows(data, train_idx), batch_size=32, shuffle=True))
    model.eval()
    return lambda idx: loss_per_row(model, idx)
```

## No extra fit: `StreamingProbe`

```python
from cvtrace.torch import StreamingProbe, masked_sampler

probe = StreamingProbe(loss, score, n=len(X), steps=steps)     # both: function(model, x, y) -> (batch,)
for k in range(5):
    model = Net()
    optimizer = torch.optim.AdamW(model.parameters(), lr=1e-3)
    train, test = probe.start(k, model, optimizer)
    for rows in batches(train):                                # ``steps`` batches in total
        optimizer.zero_grad()
        loss(model, X[rows], y[rows]).mean().backward()
        probe.step(rows, X[rows], y[rows])                     # after backward, before clipping
        optimizer.step()
    probe.finish(X[test], y[test])
print(probe.result())
```

While two of the five models train, the probe follows the first-order effect of a few training rows through
every optimizer step. It gives the number of
[`CVProbe`](API_REFERENCE.md) without stored checkpoints. Training itself does not change.
[`examples/torch_2_streaming.py`](../examples/torch_2_streaming.py) is a complete script.

*Time and memory.* A round needs a second derivative at every step of the two followed models, and keeps one vector of
the size of the parameters, with `Adam` two more for the moments. The memory does not depend on the number of
steps. `rounds=1` halves the extra time and gives no `noise_sd`. Measured on one CPU core with batches of 16:

| Network | Parameters | Extra time per step, in plain steps: one round | two rounds | Peak memory: plain | two rounds |
|---|--:|--:|--:|--:|--:|
| two layers | 1,786 | 7 | 11 | 85 MB | 102 MB |
| convolutions with batch normalisation, 8 x 8 pixels | 6,418 | 7 | 13 | 96 MB | 108 MB |
| the same, wider, 32 x 32 pixels | 94,762 | 8 | 14 | 109 MB | 229 MB |
| transformer, 32 tokens | 525,834 | 4 | 8 | 103 MB | 173 MB |
| transformer, 64 tokens | 3,417,610 | 3 | 6 | 204 MB | 635 MB |

The memory is what training adds to Python and PyTorch themselves. Two of the K models are followed, so the extra
time counts 2/K times: five folds take 1 + 0.4 x 6 = 3.4 times as long for the last line. For networks that take
about a millisecond per step, the overhead of the second derivative counts too, and the example takes 7 seconds
instead of 0.6. The table comes from `python -m reproduce.torch_cost --full`.

*Supported.* One model on one device, learning-rate schedules, weight decay, momentum, parameter groups, frozen and
tied parameters, dropout, `bf16` autocast, `clip_grad_norm_` (pass `max_grad_norm=`), row weights (pass `weight=` to
`step`), and batch normalisation with its running averages. The tests compare the readings with those of `CVProbe`.
They also compare the derivatives with training runs in which a few rows count a little more, through convolutions,
attention, recurrent layers and the usual normalisations.

*Refused.* The probe checks what it can, and raises an error where its number would be wrong:

- a gradient that is not that of the batch: accumulated, scaled, or with a penalty inside;
- parameters that are not where the optimizer should have led them: undeclared clipping, averaged weights, a
  checkpoint loaded on the way;
- another number of steps than announced, which is what early stopping leads to;
- a loss that mixes the rows of a batch in another way than batch normalisation, and layers with a state of their
  own, such as spectral normalisation;
- other optimizers, and scores without a derivative, such as the error rate.

*Not seen.* The probe cannot tell that rows were blended before they reached it, as in mixup, or that losses chose the
learning rate or the next batch, as with `ReduceLROnPlateau`. Its number would then miss a part of the influence. Use
two extra fits.

## When not to trust the interval

Every result carries `noise_sd`, the standard error of the reading in units of the variance within folds, and
`notes` in plain words.

- **`noise_sd` above 2: the reading is mostly noise.** Then the interval is long, up to 1.64 times the usual one
  for five random folds. It says little about how dependent the folds are. Below 0.6 the length is close to what
  it should be. More extra fits help: four instead of two make `noise_sd` about 0.7 times as large.
- **Unstable training.** If leaving out ten rows leads to another network, the reading is noisy. In the network of
  the first example `noise_sd` was between 0.4 and 0.8 with `AdamW` at a learning rate of 0.003, and between 0.7 and 7
  with momentum at 0.05.
- **Few rows with a loss.** A classifier that errs on 4% of 400 rows has its whole loss on 16 rows. In five runs
  `noise_sd` was between 1.7 and 9. Use a smooth score, more rows or more extra fits. If no row errs, pass
  `loss_bounds=(0, 1)`.
- **Few observations.** The table below is for 40 rows per fold. With many fewer rows, or groups, take the interval
  as rough.
- **Dependent rows.** Copies, frames of a video or visits of a patient in different folds make the score itself too
  good. Use `groups=`.
- **Choices made outside.** If the network was chosen because it did best in this very cross-validation, its score is
  too good, and no error bar repairs that. Put the choice into `train_fn`.
- **Other data.** The interval is about new data from the source of the training data.

## Does it cover?

Four recipes for a network with one hidden layer of 16 units, 200 rows, 100 features, five folds, Brier score. Every
coverage comes from 200 simulated data sets, with its standard error in brackets. The truth is the average risk
of the five fold models on 4,000 new rows, and the nominal level is 95%.

| Training | Interval | Coverage | Length | `noise_sd`, median |
|---|---|---|--:|--:|
| `AdamW`, 5 epochs | usual | 0.860 (0.025) | 0.71 |  |
|  | two extra fits | 0.965 (0.013) | 1.04 | 0.63 |
|  | `StreamingProbe` | 0.940 (0.017) | 0.94 | 0.28 |
| momentum and batch normalisation, 5 epochs | usual | 0.850 (0.025) | 0.75 |  |
|  | two extra fits | 0.955 (0.015) | 1.06 | 0.62 |
|  | `StreamingProbe` | 0.935 (0.017) | 0.96 | 0.25 |
| the same with early stopping | usual | 0.960 (0.014) | 0.91 |  |
|  | two extra fits | 0.965 (0.013) | 1.18 | 0.38 |
| `AdamW` and dropout 0.5, 8 epochs | usual | 0.825 (0.027) | 0.74 |  |
|  | two extra fits | 0.980 (0.010) | 1.20 | 1.51 |
|  | two extra fits, `weights=True` | 0.970 (0.012) | 1.06 | 0.63 |

"Length" is the mean length relative to the right one, 1.96 times the standard deviation of the error over the 200
data sets. With early stopping these folds hardly depend on each other, and the usual error bar is good enough. The
table comes from `python -m reproduce.torch_coverage --full --jobs 2`.
