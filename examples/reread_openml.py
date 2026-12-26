"""Error bar for a repeated cross-validation from the OpenML archive. No model is trained.

    python examples/reread_openml.py 185577                 one run: its accuracy
    python examples/reread_openml.py 185577 169175          two runs on one task: their difference
    python examples/reread_openml.py --file a.arff b.arff   the same from files, without network

The archive holds the prediction for every row in every round. That is all `swap_bar` needs. The two
runs above are a random forest and a single tree, ten rounds of ten folds, 1,000 rows.
"""

import argparse
import csv
import io
import json
import re
import urllib.request
from pathlib import Path

import numpy as np

from cvtrace import swap_bar

RUN = "https://www.openml.org/api/v1/json/run/{}"


def download(run: str) -> str:
    """The file with the predictions of a run."""
    def get(url):
        request = urllib.request.Request(url, headers={"User-Agent": "cvtrace-example"})
        with urllib.request.urlopen(request, timeout=120) as answer:
            return answer.read().decode("utf-8", "replace")

    files = json.loads(get(RUN.format(int(run))))["run"]["output_data"]["file"]
    return get(next(file["url"] for file in files if file["name"] == "predictions"))


def tables(text: str) -> tuple[np.ndarray, np.ndarray]:
    """Losses, 1 for a wrong prediction, and folds, both of shape (rounds, rows)."""
    head, data = re.split(r"(?im)^\s*@data\s*$", text, maxsplit=1)
    names = re.findall(r"(?im)^\s*@attribute\s+('[^']*'|\"[^\"]*\"|\S+)", head)
    names = [name.strip("'\" ").lower() for name in names]
    lines = csv.reader(io.StringIO(data.strip()), quotechar="'", escapechar="\\",
                       skipinitialspace=True)
    entries = [line for line in lines if len(line) == len(names) and not line[0].startswith("%")]
    column = dict(zip(names, zip(*entries, strict=True), strict=True))
    repeat, fold, row = (np.array(column[name], dtype=float).astype(int)
                         for name in ("repeat", "fold", "row_id"))
    row = np.unique(row, return_inverse=True)[1]
    shape = repeat.max() + 1, row.max() + 1
    if len(row) != shape[0] * shape[1]:
        raise SystemExit("not every row was tested once in every round")
    losses, folds = np.full(shape, np.nan), np.full(shape, -1)
    losses[repeat, row] = np.array(column["prediction"]) != np.array(column["correct"])
    folds[repeat, row] = fold
    return losses, folds


def main() -> None:
    """Read one or two runs, print the interval and how it compares with the usual one."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("runs", nargs="+", metavar="run", help="one or two numbers of runs")
    parser.add_argument("--file", action="store_true", help="the arguments are files")
    options = parser.parse_args()
    if len(options.runs) > 2:
        parser.error("compare two runs at a time")

    texts = [Path(run).read_text(encoding="utf-8") if options.file else download(run)
             for run in options.runs]
    (losses, folds), *others = [tables(text) for text in texts]
    for other, its_folds in others:
        if not np.array_equal(folds, its_folds):
            raise SystemExit("the two runs do not share their folds")
        losses = losses - other
    bar = swap_bar(losses, folds)

    K = folds.max() + 1
    scores = [losses[r, folds[r] == k].mean() for r in range(len(losses)) for k in range(K)]
    usual = 196 * np.std(scores, ddof=1) / len(scores) ** 0.5
    # the loss is 1 - accuracy, so the ends change places
    middle, low, high = (100 * ((not others) - bar[end]) for end in ("estimate", "high", "low"))
    print(f"{'difference in accuracy' if others else 'accuracy'} {middle:.1f} points, "
          f"95% interval [{low:.1f}, {high:.1f}]  "
          f"({len(losses)} rounds of {K} folds, {losses.shape[1]} rows)")
    print(bar["why"])
    print(f"the spread of the {len(scores)} fold scores would give +/- {usual:.1f} instead of "
          f"+/- {(high - low) / 2:.1f}")
    if others:
        better = "the first run is better" if low > 0 else "the second run is better"
        print(better if low * high > 0 else "the data do not settle which run is better")


if __name__ == "__main__":
    main()
