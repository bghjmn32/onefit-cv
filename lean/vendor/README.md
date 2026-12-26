# Third-party files

The library uses two files of other Lean projects, so that it depends on Mathlib only. Both are distributed under the Apache
License 2.0 and import nothing but Mathlib. One is included, the other is fetched.

| file | content | origin | changes |
|---|---|---|---|
| `SLT/EfronStein.lean`, included | the Efron–Stein inequality | <https://github.com/YuanheZ/lean-stat-learning-theory>, commit `d0f506f0a695018265dccb33bcb05e2f5ca1c876`; license in `LICENSE-SLT` | one line, for Mathlib v4.37.1: in `condExpExceptCoord_stronglyMeasurable`, `measurable_pi_lambda _` became `Measurable.of_eval` |
| `ProbabilityApproximation/Stein/IndicatorSolution.lean`, fetched | the solution of Stein's equation for an indicator function | <https://github.com/Polarnova/ProbabilityApproximation>, commit `a2fc5bda874d9b69186c0ba165bf79f3b9897662`; Copyright (c) 2026 Asher Yan; license in `LICENSE-ProbabilityApproximation` | none |

The second file is used without any change and is not part of this repository. Before the first `lake build`, run in the root
of the repository

    bash lean/scripts/fetch_vendor_deps.sh

It downloads the file at this commit and puts it into this folder only if its SHA-256 is

    041bb01a40afd45379a8dc1abf23f5a92e4d2ed0067d3e74a0cc93a934d0cfc4

Without a network, put the file into any directory and name it: `LEAN_VENDOR_CACHE=DIRECTORY bash
lean/scripts/fetch_vendor_deps.sh --from-cache`. The check is the same. The header of the file, with its authors and its licence,
stays as it was published.
