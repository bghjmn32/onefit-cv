"""A Hugging Face ``Trainer`` as the training code of :func:`cvtrace.torch.cross_val_ci`."""

from __future__ import annotations

from collections.abc import Callable

import numpy as np
import torch
from torch.utils.data import SequentialSampler, Subset

from .rows import DropRows

PACKAGES = ("transformers", "accelerate", "peft", "datasets")


def trainer_fit(
    make_trainer: Callable, dataset, loss: Callable | None = None, blank: Callable | None = None
) -> Callable:
    """Turn a script around a ``Trainer`` into the ``train_fn`` of :func:`cross_val_ci`.

    ::

        def make_trainer(train_dataset, seed):
            model = AutoModelForSequenceClassification.from_pretrained(name)
            args = TrainingArguments(tempfile.mkdtemp(), seed=seed, num_train_epochs=3)
            return Trainer(model, args, train_dataset=train_dataset, processing_class=tokenizer)

        print(cross_val_ci(trainer_fit(make_trainer, dataset), n=len(dataset)))

    Mixed precision, LoRA, schedules, gradient accumulation and callbacks need no change, because
    the ``Trainer`` is only trained and asked for predictions.

    Parameters
    ----------
    make_trainer
        ``make_trainer(train_dataset, seed)`` returns a new ``Trainer`` around a new model.  It
        must train on the ``train_dataset`` it gets: a :class:`DropRows` over ``dataset``, whose
        length does not change when rows are left out.  For early stopping, take the evaluation
        set out of it with ``torch.utils.data.random_split``.  Give every run an ``output_dir`` of
        its own.
    dataset
        The complete tokenised data set, row ``i`` at index ``i``.
    loss
        ``loss(predictions, label_ids)``, called with what ``Trainer.predict`` returns, gives one
        number per row.  The default is the cross-entropy of class scores with integer labels, or
        the squared error of one output per row with float labels.
    blank
        Recommended if the model uses dropout and its loss is the cross-entropy: ``lambda item:
        {**item, "labels": -100}``.  A row left out then keeps its place in the batch and has no
        influence, and the masks of dropout are the same in both fits, see :class:`DropRows`.
    """
    row_loss = _usual_loss if loss is None else loss

    def train_fn(train_idx, seed):
        rows = DropRows(dataset, train_idx, blank=blank)
        try:
            trainer = make_trainer(rows, seed)
        except ModuleNotFoundError as error:
            if (error.name or "").split(".")[0] not in PACKAGES:
                raise
            raise ModuleNotFoundError(
                f"trainer_fit runs a Hugging Face Trainer, and {error.name} is not installed: pip "
                "install transformers accelerate. For your own training loop pass a train_fn to "
                "cross_val_ci", name=error.name) from error
        if not all(callable(getattr(trainer, name, None)) for name in ("train", "predict")):
            raise TypeError("make_trainer(train_dataset, seed) must return a Trainer, not "
                            f"{type(trainer).__name__}")
        if getattr(trainer, "train_dataset", rows) is dataset:
            raise ValueError("the Trainer trains on the complete data set, held-out rows included: "
                             "give it the train_dataset that make_trainer receives")
        trainer.train()

        def eval_fn(idx):
            if hasattr(trainer, "_get_eval_sampler"):
                # With group_by_length the Trainer sorts the evaluation set by length as well.
                trainer._get_eval_sampler = SequentialSampler
            output = trainer.predict(Subset(dataset, idx.tolist()))
            return row_loss(output.predictions, output.label_ids)

        return eval_fn

    return train_fn


def _usual_loss(predictions, labels):
    """Cross-entropy for class scores and integer labels, squared error for one float per row."""
    if isinstance(predictions, tuple | list):
        predictions = predictions[0]
    if predictions is not None and labels is not None and not isinstance(labels, tuple | list):
        scores, labels = torch.as_tensor(np.asarray(predictions)).double(), np.asarray(labels)
        classes = labels.ndim == 1 and labels.dtype.kind in "iu"
        if classes and scores.ndim == 2 and scores.shape[1] > 1:
            return torch.nn.functional.cross_entropy(
                scores, torch.as_tensor(labels).long(), reduction="none")
        if labels.dtype.kind == "f" and scores.numel() == labels.size == len(labels):
            return (scores.reshape(-1) - torch.as_tensor(labels).double().reshape(-1)) ** 2
    raise ValueError("no usual loss for these predictions and labels: pass loss=, a function of "
                     "(predictions, label_ids) that returns one number per row")
