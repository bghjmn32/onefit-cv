"""Command line: ``cvtrace audit predictions.csv`` and ``cvtrace selfcheck``."""

from __future__ import annotations

import argparse
import json
import sys

__all__ = ["main"]

AUDIT = """\
Check the error bar of a finished cross-validation run from a CSV file with one line per row:
its fold, its true value and the prediction of the model that did not train on it.

  cvtrace audit predictions.csv
  cvtrace audit old.csv --fold "CV split" --truth status --proba risk --metric roc_auc

To measure how much longer the error bar must be, train two more models:

  cvtrace audit predictions.csv --plan next.csv                       rows of the first extra model
  cvtrace audit predictions.csv --extra first.csv --plan next.csv     rows of the second one
  cvtrace audit predictions.csv --extra first.csv second.csv          the measured interval

One model is enough with --extra-fits 1 in both calls. The interval is then often shorter for trees
and networks, and longer for the accuracy of linear models.

If the cross-validation was repeated, no more models are needed: use one line per row and round,
with a column 'repeat' for the round and a column 'id' for the row. Rounds with the same folds are
runs with other seeds. Add --own-seeds if no two models had the same seed: the interval is shorter.
"""


def _parser() -> argparse.ArgumentParser:
    from . import __version__

    parser = argparse.ArgumentParser(
        prog="cvtrace", description="Error bars for K-fold cross-validation that account for the "
        "covariance between folds.")
    parser.add_argument("--version", action="version", version=f"cvtrace {__version__}")
    commands = parser.add_subparsers(dest="command", metavar="command", required=True)
    audit = commands.add_parser(
        "audit", help="check the error bar of old predictions in a CSV file", description=AUDIT,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    audit.add_argument("file", help="CSV file (.csv or .csv.gz) with one line per row of the data")
    columns = audit.add_argument_group("columns, found by their usual names if not given")
    columns.add_argument("--fold", metavar="NAME", help="fold in which the row was held out")
    columns.add_argument("--truth", metavar="NAME", help="true label or number")
    columns.add_argument("--pred", metavar="NAME", help="predicted label or number")
    columns.add_argument("--proba", metavar="NAME", help="probability of the second class, or one "
                         "column per class, separated by commas")
    columns.add_argument("--loss", metavar="NAME", help="loss of the row, replaces truth and pred")
    columns.add_argument("--group", metavar="NAME", help="group of the row, such as the patient")
    columns.add_argument("--positive", metavar="LABEL", help="label that counts as positive, for "
                         "f1, precision, recall and --proba; default: the last in sorted order")
    options = audit.add_argument_group("options")
    options.add_argument("--metric", metavar="NAME", help="score, such as accuracy, roc_auc, f1, "
                         "r2 or log_loss; chosen from the columns if not given")
    options.add_argument("--level", type=float, default=0.95,
                         help="confidence level (default 0.95)")
    options.add_argument("--extra", nargs="+", default=[], metavar="FILE",
                         help="predictions of the extra models, in order, with a column 'row'")
    options.add_argument("--extra-fits", type=int, default=2, metavar="N",
                         help="extra models to plan: 2 (default), 4, or a single one")
    options.add_argument("--own-seeds", action="store_true",
                         help="no two models had the same seed; matters if rounds have the same "
                         "folds")
    options.add_argument("--plan", metavar="FILE",
                         help="write the rows of the next extra model to this CSV file")
    options.add_argument("--seed", type=int, default=0,
                         help="seed for the rows of the extra models; keep it between two calls")
    options.add_argument("--json", action="store_true", help="print a JSON object instead of text")
    check = commands.add_parser(
        "selfcheck", help="small simulation: how often do the two error bars cover the truth here?")
    check.add_argument("--seconds", type=float, default=20, help="time limit (default 20)")
    check.add_argument("--json", action="store_true", help="print a JSON object instead of text")
    return parser


def main(arguments=None) -> int:
    """Run the command line and return the exit code."""
    options = _parser().parse_args(arguments)
    try:
        return _selfcheck(options) if options.command == "selfcheck" else _audit(options)
    except (ValueError, OSError) as error:
        print(f"cvtrace: {error}", file=sys.stderr)
        return 2


def _audit(options) -> int:
    from ._audit import audit

    report = audit(
        options.file, fold=options.fold, truth=options.truth, pred=options.pred,
        proba=options.proba, loss=options.loss, group=options.group, metric=options.metric,
        extra=options.extra, extra_fits=options.extra_fits, level=options.level,
        random_state=options.seed, positive=options.positive, own_seeds=options.own_seeds)
    if options.plan and report.next_fit is not None:
        report.next_fit.to_csv(options.plan)
    if options.json:
        print(json.dumps(report.to_dict(), indent=2, allow_nan=False))
        return 0
    print(str(report).replace("own_seeds=True", "--own-seeds"))
    if options.plan:
        print(f"\nThe rows are in {options.plan}: train on 'train', predict 'predict'."
              if report.next_fit is not None else "\nNo further model is needed; no plan written.")
    elif report.next_fit is not None:
        print("  --plan next.csv writes all rows to a file")
        if options.extra_fits == 2 and not options.extra:
            print("  --extra-fits 1 plans one model instead of two")
    return 0


def _selfcheck(options) -> int:
    from ._selfcheck import selfcheck

    result = selfcheck(seconds=options.seconds, verbose=False)
    print(json.dumps(result.to_dict(), indent=2) if options.json else result)
    return 0 if result.ok else 1


if __name__ == "__main__":
    sys.exit(main())
