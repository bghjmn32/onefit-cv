"""Error bar for a small transformer that a Hugging Face ``Trainer`` trains.

``trainer_fit`` turns a function that builds a ``Trainer`` into the ``train_fn`` of
``cross_val_ci``. LoRA, mixed precision, schedules and early stopping stay in the ``Trainer``, which
is only trained and asked for predictions. Unless ``transformers`` and ``accelerate`` are installed,
a small class with the same two methods stands in, so the example always runs. The network starts
from random numbers and learns which half of a sequence has the larger tokens; one label in ten is
wrong.
"""

import tempfile
from importlib.util import find_spec
from types import SimpleNamespace

import torch
from torch import nn
from torch.nn.functional import cross_entropy
from torch.utils.data import DataLoader

from cvtrace.torch import cross_val_ci, trainer_fit

torch.set_num_threads(1)
n, length, vocabulary = 300, 12, 20
g = torch.Generator().manual_seed(0)
tokens = torch.randint(0, vocabulary, (n, length), generator=g)
first, second = tokens.float().chunk(2, dim=1)
labels = (first.mean(1) > second.mean(1)) ^ (torch.rand(n, generator=g) < 0.1)
dataset = [{"input_ids": x, "labels": y} for x, y in zip(tokens, labels.long(), strict=True)]


class Classifier(nn.Module):
    """One block of attention, with the inputs and outputs that a ``Trainer`` expects."""

    def __init__(self, width=32):
        super().__init__()
        self.embed = nn.Embedding(vocabulary, width)
        self.place = nn.Embedding(length, width)
        self.block = nn.TransformerEncoderLayer(width, 4, 2 * width, batch_first=True)
        self.head = nn.Linear(width, 2)

    def forward(self, input_ids, labels=None):
        x = self.embed(input_ids) + self.place.weight[: input_ids.shape[1]]
        logits = self.head(self.block(x).amax(1))
        out = {"logits": logits}
        return out if labels is None else {"loss": cross_entropy(logits, labels), **out}


if find_spec("transformers") and find_spec("accelerate"):
    from transformers import Trainer, TrainingArguments
else:

    class TrainingArguments(SimpleNamespace):
        max_grad_norm = 1.0

    class Trainer:
        """What matters here of ``transformers.Trainer``."""

        def __init__(self, model, args, train_dataset):
            self.model, self.args, self.train_dataset = model, args, train_dataset

        def train(self):
            args, model = self.args, self.model.train()
            loader = DataLoader(self.train_dataset, args.per_device_train_batch_size, shuffle=True,
                                generator=torch.Generator().manual_seed(args.seed))
            optimizer = torch.optim.AdamW(model.parameters(), lr=args.learning_rate)
            total = args.num_train_epochs * len(loader)
            schedule = torch.optim.lr_scheduler.LambdaLR(optimizer, lambda t: 1 - t / total)
            for _ in range(args.num_train_epochs):
                for batch in loader:
                    model(**batch)["loss"].backward()
                    nn.utils.clip_grad_norm_(model.parameters(), args.max_grad_norm)
                    optimizer.step()
                    schedule.step()
                    optimizer.zero_grad()

        def predict(self, test_dataset):
            model, loader = self.model.eval(), DataLoader(test_dataset, batch_size=64)
            with torch.no_grad():
                parts = [(model(b["input_ids"])["logits"], b["labels"]) for b in loader]
            scores, truth = (torch.cat(x).numpy() for x in zip(*parts, strict=True))
            return SimpleNamespace(predictions=scores, label_ids=truth)


def make_trainer(train_dataset, seed):
    args = TrainingArguments(
        output_dir=tempfile.mkdtemp(), seed=seed, num_train_epochs=6, learning_rate=1e-3,
        per_device_train_batch_size=16, report_to="none", save_strategy="no",
        logging_strategy="no", disable_tqdm=True, use_cpu=True,
    )  # fmt: skip
    return Trainer(model=Classifier(), args=args, train_dataset=train_dataset)


def blank(item):
    """What a row that is left out looks like. The cross-entropy ignores the label -100.

    It keeps its place in the batch, so the masks of dropout are the same in both fits.
    """
    return {**item, "labels": torch.tensor(-100)}


if __name__ == "__main__":
    result = cross_val_ci(trainer_fit(make_trainer, dataset, blank=blank), n=n, cv=5)
    print(result)
