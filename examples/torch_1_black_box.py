"""Error bar for a convolutional network with batch normalisation and early stopping.

Any training code can be used: put it into a function of ``train_idx`` and ``seed`` that returns the
losses of the held-out rows. Five folds are trained as always, and two more fits show how much the
folds depend on each other. The data are 400 of the 8 x 8 digits of scikit-learn, with noise added
to the pixels.
"""

import torch
from sklearn.datasets import load_digits
from torch import nn
from torch.nn.functional import cross_entropy, one_hot
from torch.utils.data import DataLoader, TensorDataset, random_split

from cvtrace.torch import DropRows, cross_val_ci, refit_noise

torch.set_num_threads(1)
digits = load_digits()
X = torch.tensor(digits.images[:400], dtype=torch.float32)[:, None] / 16
X += 0.3 * torch.randn(X.shape, generator=torch.Generator().manual_seed(0))
y = torch.tensor(digits.target[:400])
data = TensorDataset(X, y)


def train_fn(train_idx, seed):
    model = nn.Sequential(
        nn.Conv2d(1, 8, 3, padding=1, bias=False), nn.BatchNorm2d(8), nn.ReLU(), nn.MaxPool2d(2),
        nn.Conv2d(8, 16, 3, padding=1, bias=False), nn.BatchNorm2d(16), nn.ReLU(), nn.MaxPool2d(2),
        nn.Flatten(), nn.Linear(64, 10),
    )  # fmt: skip
    optimizer = torch.optim.AdamW(model.parameters(), lr=0.003)
    # DropRows stands for Subset. It keeps every other row in its batch when rows are left out.
    train, validation = random_split(DropRows(data, train_idx), [0.8, 0.2])
    best, waited = float("inf"), 0
    for _ in range(20):
        model.train()
        for a, b in DataLoader(train, batch_size=32, shuffle=True, drop_last=True):
            optimizer.zero_grad()
            cross_entropy(model(a), b).backward()
            optimizer.step()
        model.eval()
        with torch.no_grad():
            error = sum(cross_entropy(model(a), b, reduction="sum").item()
                        for a, b in DataLoader(validation, batch_size=64))
        if error < best:
            best, waited = error, 0
            weights = {name: value.clone() for name, value in model.state_dict().items()}
        else:
            waited += 1
            if waited == 2:
                break
    model.load_state_dict(weights)

    def eval_fn(idx):  # one loss per row: the Brier score
        with torch.no_grad():
            return ((model(X[idx]).softmax(-1) - one_hot(y[idx], 10)) ** 2).sum(-1)

    return eval_fn


if __name__ == "__main__":
    print(refit_noise(train_fn, n=len(data)))
    result = cross_val_ci(train_fn, n=len(data), cv=5)
    print(result)
