# Certificate for nested least squares: worst-case limiting miscoverage at most 4.358%

```bash
python reproduce/nested_ols_uniform_certificate.py --rebuild-tables
python reproduce/nested_ols_uniform_certificate.py --integer-verify    # all blocks once more, in 64-bit integers
```

It takes about a minute with `gcc` on a processor with AVX2. Otherwise the same bound is computed in 64-bit integers, by
[`int_cert74.c`](nested_ols_certificate/int_cert74.c) if there is a `gcc` (about five minutes of processor time for the 74 blocks,
shared by the processes of `--jobs`), and otherwise with numpy, which takes much longer. `--method integer` asks for the integers
only, `--integer-verify` for both. Nothing else is needed.
`--second-method` integrates in another order and needs scipy.

**Model.** The five-fold (`K = 5`) nested least-squares comparison of arXiv:2612.26897v1, Section S6.2: a common feature vector
`W` in `R^3`, an added one `V` in `R^2`, all features and the errors independent `N(0, 1)`; the loss of least squares on `(W, V)` minus
that of least squares on `W`, with squared loss and no intercept. `N` is a multiple of 25, `a = N / 25 >= 2`, and one more fit of
each learner has a new fold, fixed beforehand, with `a` rows of every old one and equal weights `w_k = 1`. The interval is the
full two-sided one, `estimate +- 2.05 sqrt((D + Q) / N)` with the variance `D` within a fold and the reading `Q` of the new fold,
without early stopping.

**Two domains that must not be confused.**

- `beta`, the coefficients of `V`, is the parameter of the regression. The statement of the paper is uniform over the closed
  unit ball `||beta||_2 <= 1`, and `beta` may change with `N`.
- `tau` is the argument of the limiting probability below, the drift on the scale `1 / sqrt(N)`. The programs bound `p(tau)` for
  all `tau` in `[0, infinity)`, because `sqrt(N) ||beta||_2` can grow without bound inside the ball.

**The limiting probability.** Let `X`, `Y` be standard normal, `A` chi-squared with 8 and `H` with 2 degrees of freedom, all
independent. For `tau >= 0`

    p(tau) = P( |X (X + tau) + Y^2 - A/4| > 2.05 sqrt((X + tau)^2 + Y^2 + 7 A/32 + 5 H/8) ).

**What is certified.**

| Statement | Bound |
|---|---|
| `p(tau)` for `tau` in `[0, 64]`, 74 blocks without a gap | at most 0.0435706368 with certv2.c, 0.0435716063 in integers |
| `p(tau)` for `tau >= 64`, by a formula | below 0.04216140 |
| both, for every `tau >= 0` | below 0.04358 |
| miscoverage of `estimate +- 2.77 sqrt(D / N)` at `tau = 0`, by `lowD.py` | above 0.05038696 |

By the last row a fixed multiple `c` for which `estimate +- c sqrt(D / N)` misses at most 5% at `tau = 0` is larger than 2.77.
Where `Q / D` tends to 0, that is far from `tau = 0`, OneFit has `2.05 / c < 205 / 277 < 0.7401` times its length, which is
about 26% less. This compares OneFit with symmetric intervals that use a fixed multiple of `sqrt(D / N)`. It says nothing
about intervals that adapt to the data, such as those of arXiv:2612.26897v1.

**What follows for the regression.** By Theorem 4 of the paper, `sup_{tau >= 0} p(tau) <= 0.04358` gives
`limsup_{N -> infinity, 25 | N} sup_{||beta||_2 <= 1} P(miss) <= 0.04358`: the worst-case asymptotic miscoverage over the ball is at
most 4.358%, and the uniform asymptotic coverage at least 95%. The expected length is `O(1/N + ||beta||_2 / sqrt(N))`, uniformly over
the same ball.

**What is not certified here.** The programs bound `p(tau)`. The step from `p(tau)` to the regression, uniformly over the ball,
is a statement of the paper with a proof of its own. For a finite `N` the coverage can be below
95%. In a simulation with 100 rows and the added coefficients (0.8, 0) it was 93.7%. No other learner, number of folds or
distribution is covered.

**How the bound works.** Given `X`, `Y` and `A` the interval misses if `H` is below a quadratic expression `R`, so
`p(tau) = E[F(R)]` with the distribution function `F` of `H`. The largest `R` over a cell of `(X, Y^2, A)` and a block of `tau`
follows from convexity, from the vertex of a quadratic and from a bound of the second derivative; the derivation is at the
top of [`certv2.c`](nested_ols_certificate/certv2.c). All operations round up, and the program tests this before it starts.
A block with a bound above 0.0436 is halved.

**Tables.** [`gentab.py`](nested_ols_certificate/gentab.py) computes upper bounds of the probabilities of all cells, in
integer arithmetic with rounding outward, and compares the files with these hashes:

| File in `nested_ols_certificate/tab/` | SHA-256 |
|---|---|
| `x_g.bin`, X | `4e69e0e914bf36a54b85e28752bbeff6526ac0b30254d28ebe5b2988aa683dfd` |
| `y1_128.bin`, Y^2 | `272ff04b0237f04f3f55a0564d08740304f071c901cc9d82d927065741acab46` |
| `w2_5_128.bin`, A / 4 | `62c01245399b83542d447bd9b658f3fe176f9d452a677a19664de50b8a2d9109` |
| `F_2.bin`, the distribution function of H, by `gentab.Ftab(2)` | `3211329828f64753d0989455db3fbf0d6a0aae9a0b1ddcdef6fc10ec5dd4d595` |

`bounds.json` in the same directory has all 74 blocks with their bounds, as `--out` writes them.

**Degree of proof.** `certv2.c` and the integer version round every step outward and share only the tables. `integer.py` and
`int_cert74.c` are the same integer calculation twice; their largest bound is 46,784,656 / 2^30. `cert2.py` uses
double precision with explicit margins and the special functions of scipy, so its 4.750% is an independent numerical check.
None of the programs has been verified formally.
