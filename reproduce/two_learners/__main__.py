"""Two learners, one more fit of each: how often seven intervals are right about the winner.

    python -m reproduce.two_learners                             small runs, 10 seconds, no download
    python -m reproduce.two_learners --data-dir DIR              the stored runs, 2 seconds
    python -m reproduce.two_learners --data-dir DIR --check OLD  and compare with earlier tables

Both ways use the same code and print the same tables.  Without ``--data-dir`` the runs are made
first, on simulated data and on two small tables of scikit-learn.  The files of ``--data-dir`` and
the columns are described in ``reproduce/two_learners/README.md``.
"""

from __future__ import annotations

import argparse
import csv
import sys
import tempfile
import time
from pathlib import Path

if __package__ in (None, ""):  # executed as a file
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = "reproduce.two_learners"

from reproduce._common import show  # isort: skip

from reproduce.simulation import write_csv
from reproduce.two_learners import benchmark, draws, smoke
from reproduce.two_learners.archive import load

PERCENT = {"right": "6.2f", "wrong": "6.2f", "undecided": "9.2f"}


def tables(directory: Path) -> dict[str, list[dict]]:
    """Every table of the runs in ``directory``, by the name of its file."""
    found = {}
    rows = []
    for draw in "fresh", "earlier":
        if (directory / f"{draw}_draws.npz").exists():
            rows += draws.by_setting(load(directory / f"{draw}_draws.npz"), draw)
    if rows:
        added = [row for row in rows if row["part"] == "added features"]
        found = {"settings": rows, "comparison": draws.main_table(rows),
                 "over_5_percent": draws.coverage_by_setting(rows),
                 "added_features_by_learner": draws.together(added, ("learner", "folds")),
                 "added_features_by_data": draws.together(added, ("data", "learner"))}
    if (directory / "benchmark_single.npz").exists():
        rows = benchmark.single(load(directory / "benchmark_single.npz"))
        if (directory / "benchmark_published.csv").exists():
            rows += benchmark.published(directory / "benchmark_published.csv")
        found["benchmark_settings"], found["benchmark"] = rows, benchmark.reached(rows)
    if (directory / "benchmark_pairs.npz").exists():
        rows = benchmark.pairs(load(directory / "benchmark_pairs.npz"))
        found["benchmark_pair_settings"] = rows
        found["benchmark_pairs"] = benchmark.pairs_together(rows)
    if not found:
        raise FileNotFoundError(f"{directory} holds none of the files that are listed in "
                                "reproduce/two_learners/README.md")
    return found


def report(found: dict[str, list[dict]]) -> None:
    """Print the tables that take settings together."""
    if "comparison" in found:
        print("Two learners. Percent of the runs; length relative to the conventional interval and "
              "to the ideal one.")
        show(found["comparison"], {
            "setting": "<30s", "interval": "<20s", "draws": "<7s", "settings": "8d", "fits": "<7s",
            "runs": "7d", "coverage": "8.2f", "error": "5.2f", **PERCENT, "length": "8.3f",
            "ideal": "8.3f"})
        print("\nSettings in which an interval misses the target in more than 5% of the runs.")
        show(found["over_5_percent"], {"interval": "<20s", "draws": "<7s", "settings": "8d",
                                       "above": "5d", "open": "4d", "not above": "9d"})
    if "benchmark" in found:
        print("\nPublic benchmark, one learner. Settings in which an interval covers often enough.")
        show(found["benchmark"], {
            "interval": "<33s", "fits": "4d", "settings": "8d", "classes": "7d", "numbers": "7d",
            "both": "4d", "corrected": "9d", "length": "8.2f"})
    if "benchmark_pairs" in found:
        print("\nPublic benchmark, two learners. Percent of the runs; settings above 5%.")
        show(found["benchmark_pairs"], {
            "folds": "5d", "interval": "<20s", "fits": "4d", "settings": "8d", "runs": "6d",
            "miss": "6.2f", **PERCENT, "length": "8.2f", "above": "5d"})


def cell(text: str):
    try:
        return float(text)
    except ValueError:
        return text


def differences(new: Path, old: Path) -> tuple[int, list[str]]:
    """Cells compared, and those that differ, numbers by more than one part in a billion."""
    count, found = 0, []
    names = sorted(path.name for path in old.glob("*.csv"))
    if not names:
        raise FileNotFoundError(f"no table in {old}")
    for name in names:
        contents = []
        for path in new / name, old / name:
            with open(path, encoding="utf-8", newline="") as file:
                contents.append(list(csv.DictReader(file)))
        if len(contents[0]) != len(contents[1]):
            found.append(f"{name}: {len(contents[0])} rows, not {len(contents[1])}")
        for number, (mine, theirs) in enumerate(zip(*contents, strict=False), start=2):
            for key, text in theirs.items():
                a, b = cell(mine.get(key, "")), cell(text)
                same = (a == b if isinstance(a, str) or isinstance(b, str) else
                        abs(a - b) <= 1e-9 * max(abs(a), abs(b)))
                count += 1
                if not same:
                    found.append(f"{name}, line {number}, {key}: {mine.get(key)}, not {text}")
    return count, found


def main(argv=None) -> dict[str, list[dict]]:
    parser = argparse.ArgumentParser(description=__doc__, prog="python -m reproduce.two_learners",
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--smoke", action="store_true", help="small runs made now (default)")
    source.add_argument("--data-dir", type=Path, metavar="DIR", help="directory of the stored runs")
    parser.add_argument("--check", type=Path, metavar="OLD",
                        help="tables of an earlier run; exit code 1 if a cell differs")
    parser.add_argument("--replicates", type=int, default=200,
                        help="small runs: data sets for every simulated setting, others a tenth")
    parser.add_argument("--jobs", type=int, default=1, help="small runs: worker processes")
    parser.add_argument("--seed", type=int, default=2027, help="small runs")
    parser.add_argument("--out", type=Path, default=Path("results"))
    args, start = parser.parse_args(argv), time.time()
    if args.jobs < 1 or args.replicates < 20:
        parser.error("--jobs must be at least 1 and --replicates at least 20")
    out = args.out / "two_learners"
    if args.check and args.check.resolve() == out.resolve():
        parser.error(f"--check needs a directory other than {out}, where the tables are written")
    if args.data_dir:
        try:
            found = tables(args.data_dir)
        except FileNotFoundError as error:
            parser.error(str(error))
    else:
        with tempfile.TemporaryDirectory() as made:
            smoke.write(Path(made), args.replicates, args.seed, args.jobs)
            found = tables(Path(made))
    for name, rows in found.items():
        write_csv(out / f"{name}.csv", rows)
    report(found)
    print(f"\nwrote {len(found)} tables to {out} ({time.time() - start:.0f} s)")
    if args.check:
        count, wrong = differences(out, args.check)
        print(*wrong[:20], f"{count} cells compared with {args.check}, {len(wrong)} differences",
              sep="\n")
        if wrong:
            raise SystemExit(1)
    return found


if __name__ == "__main__":
    main()
