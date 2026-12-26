"""Compare adaptive and preset extra fits on the same recorded five-fold runs."""

import json
from pathlib import Path
from statistics import fmean


def load():
    path = Path(__file__).with_name("frozen") / "adaptive_vs_preset.json"
    return json.loads(path.read_text(encoding="utf-8"))


def main():
    data = load()
    print("95% intervals, clipped variance, common normal critical value (1.96)")
    print("Difference = adaptive - preset. Difference and paired standard error (SE) in pp.")
    for fits in ("2", "4"):
        print(f"\n{fits}-fit comparison")
        print("Setting     Pairs   Adaptive   Preset   Difference   Paired SE")
        rows = [setting[fits] for setting in data.values()]
        for name, setting in data.items():
            row = setting[fits]
            adaptive = row["adaptive"]["coverage_pct"]
            preset = row["preset"]["coverage_pct"]
            print(f"{name:<10} {setting['repetitions']:>6} {adaptive:>9.2f}% {preset:>7.2f}%"
                  f" {adaptive - preset:>+11.2f} {row['paired_se_pp']:>11.2f}")

        print("Equal-weight means across settings")
        print("Method     Coverage   Rel. width   Rel. score   Rel. RMSE   Rel. median error")
        coverage = {}
        for method in ("adaptive", "preset"):
            means = {key: fmean(row[method][key] for row in rows) for key in rows[0][method]}
            coverage[method] = means["coverage_pct"]
            print(f"{method:<10} {means['coverage_pct']:>7.2f}% {means['relative_width']:>12.3f}"
                  f" {means['relative_score']:>12.3f} {means['relative_rmse']:>11.3f}"
                  f" {means['relative_median_error']:>19.3f}")
        print(f"Mean paired difference: {coverage['adaptive'] - coverage['preset']:+.2f} pp")


if __name__ == "__main__":
    main()
