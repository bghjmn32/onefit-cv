# Building the library

The short version, in the folder `lean/` and with [elan](https://github.com/leanprover/elan) installed:

    bash scripts/fetch_vendor_deps.sh
    lake exe cache get
    LEAN_NUM_THREADS=4 lake build
    lake env bash scripts/check.sh 4 "1 2"

## Versions

| | version | fixed in |
|---|---|---|
| Lean, with its build program Lake | 4.37.1 | `lean-toolchain` |
| Mathlib | v4.37.1, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` | `lakefile.toml`, `lake-manifest.json` |
| the eight libraries that Mathlib uses | the commits of Mathlib's own release | `lake-manifest.json` |
| two files of other projects, one included and one fetched | see `vendor/README.md` | `vendor/`, `scripts/fetch_vendor_deps.sh` |

`lake update` is not needed. It would replace the pinned commits.

## What it takes

| | |
|---|---|
| system | tested on Linux, x86-64 (Ubuntu 26.04); `git` and `curl` |
| disk | about 24 GB: 3.5 GB for Lean, 8.3 GB for Mathlib and the libraries it uses, 0.5 GB for the downloads of step 2, 12.0 GB for this library |
| memory | up to 6.6 GB for one job; all but 0.7 GB of it is the compiled Mathlib, which the jobs share |
| network | steps 1 and 2 only |

10.7 GB of the disk are files `*.setup.json` that Lake writes for the modules. They can be deleted after the build;
`lake build` then still finds everything compiled:

    find .lake/build -name '*.setup.json' -delete

## Steps

**1. Lean.** elan installs the version of Lean that a project asks for:

    curl -sSfL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh
    sh elan-init.sh -y --default-toolchain none
    source ~/.elan/env

In `lean/`, the first call of `lake` then downloads Lean 4.37.1. `lake --version` prints

    Lake version 5.0.0-src+6be762c (Lean version 4.37.1)

**2. The external file and Mathlib.** `bash scripts/fetch_vendor_deps.sh` downloads `IndicatorSolution.lean` of the project
ProbabilityApproximation (Apache-2.0) at commit `a2fc5bda874d9b69186c0ba165bf79f3b9897662`, checks its SHA-256 and puts it into
`vendor/`. Then `lake exe cache get` clones Mathlib and the eight libraries into `.lake/packages`, downloads the
compiled files of Mathlib (9,211 files, 0.5 GB) into `~/.cache/mathlib`, or into `MATHLIB_CACHE_DIR` if it is set, and
unpacks them.

**3. The library.** `lake build` compiles 1,440 modules: the 1,436 of the library, the two files in `vendor/`,
`Everything` and `Headline`. `LEAN_NUM_THREADS` is the number of jobs; without it Lake starts one job per core. An
interrupted build goes on where it stopped if the command is given again. The last line is

    Build completed successfully (21381 jobs).

**4. The axioms.** `scripts/check.sh 4 "1 2"` writes the axioms of the 106 main theorems to `logs/headline.txt` and walks
through every constant of the library (`logs/axioms.txt`). It ends with

    main theorems: 106 of 106 depend on the three standard axioms only
    whole library: modules 1436, constants 36469, theorems 28926, axioms declared here 0
    all checks passed

and `git status` shows no changed file, because the two logs come out as they are in the repository. Without the last
argument the script also checks all proofs with two kernels, see "Check" in [README.md](README.md).

## Time

Measured from a fresh clone with an empty build directory, with four jobs at the lowest priority on a desktop computer with
16 cores (AMD Ryzen 9 5950X):

| step | time |
|---|--:|
| unpack the compiled Mathlib | 25 seconds |
| `lake build` | 22 minutes |
| `scripts/check.sh 4 "1 2"` | 24 seconds |

The clones of step 2 and the compiled files of Mathlib were served from copies on the same machine; downloads take extra
time. [`logs/build.txt`](logs/build.txt) comes from another build, with eight jobs, which took 16 minutes. It lists the modules in
the order in which they were compiled, with the time of each.

## If something goes wrong

* **`lake build` starts to compile Mathlib** (lines with `Built Mathlib.…`). The compiled files are missing. Stop it and
  run `lake exe cache get` again; `lake exe cache get!` downloads every file anew.
* **`IndicatorSolution.lean` is missing**, or Lake does not know the module `ProbabilityApproximation.Stein.IndicatorSolution`.
  Run `bash scripts/fetch_vendor_deps.sh`.
* **The machine runs out of memory.** Set `LEAN_NUM_THREADS=1`.
* **The machine has no network.** `lake build` and `scripts/check.sh` need none. Do steps 1 and 2 on a machine with a
  network and copy `~/.elan`, `lean/.lake/packages` and `lean/vendor/ProbabilityApproximation`.
* **Lines that begin with `info:`** are printed by the files themselves, for instance the axioms of a theorem. They do not
  report a problem.
