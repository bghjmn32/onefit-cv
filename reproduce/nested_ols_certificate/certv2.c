/* Upper bound of the limiting miscoverage p(tau) on a closed interval of tau.
 *
 * X, Y standard normal, A chi-squared with 8 and H with 2 degrees of freedom, all independent.
 * With t = X + tau, y = Y^2, w = A / 4 and z = 41/20 the interval misses if and only if
 *
 *     |X t + y - w| > z sqrt(t^2 + y + 7 w / 8 + 5 H / 8),   that is,   H < R,
 *     R = c ((X t + y - w)^2 / z^2 - t^2 - y) - d w,          c = 8/5, d = 7/5,
 *
 * hence p(tau) = E[F(R)], where F is the distribution function of H.  For a cell of (X, y, w) and a
 * block [h1, h2] of tau the largest R is bounded in three steps.
 *  1. For fixed X and tau, R is convex in (y, w): the four corners suffice.
 *  2. For fixed X, y and w, R is quadratic in t: the two ends of the block, and for |X| < z the
 *     vertex, where the value in the outer brackets is (y - w)^2 / (z^2 - X^2) - y.
 *  3. For fixed tau, y and w, the second derivative of R in X is at least -c (2 + 4 g / z^2) with
 *     g = max(0, w - y - X t): the larger of the two ends plus c (2 + 4 g / z^2) dX^2 / 8.
 * The masses of the cells, the mass outside all cells and F come from the tables of gentab.py.
 *
 * All nodes are dyadic, so t, X t, y - w, their sum and X (y - w) are exact in double precision.
 * Every other operation rounds up.  A block whose bound exceeds the target is halved.
 *
 *   gcc -O2 -frounding-math -ffp-contract=off -o certv2 certv2.c -lm
 *   ./certv2 TABLES TARGET LOW HIGH          (exit code 0: bounded by TARGET on [LOW, HIGH])
 */
#pragma GCC target("avx2")
#include <fenv.h>
#include <immintrin.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __m256d v4;
static const char *dir;
static int NX, NY, NW, M, LD;
static double *X, *MX, TX, *Y, *MY, TY, *W, *MW, TW, RS, *FU;
static double cup, clo, dlo, iz2up, z2up, z2lo;
static double *TA, *TB, *SS, *prof, *rA, *rB;

static double *rd(const char *name, long *n) {
  char fn[4096];
  snprintf(fn, sizeof fn, "%s/%s", dir, name);
  FILE *f = fopen(fn, "rb");
  if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(2); }
  fseek(f, 0, SEEK_END);
  long b = ftell(f);
  rewind(f);
  double *p = aligned_alloc(64, (b / 64 + 2) * 64);
  if (!p || fread(p, 1, b, f) != (size_t)b) exit(2);
  fclose(f);
  *n = b / 8;
  return p;
}

static double max4(v4 a) {
  double q[4];
  _mm256_storeu_pd(q, a);
  double u = q[0] > q[1] ? q[0] : q[1], v = q[2] > q[3] ? q[2] : q[3];
  return u > v ? u : v;
}

/* Node x: SS[k][j] >= max of R over the block at (y_j, w_k); T[k][j] is the maximum of the four
 * corners of a cell and rowmax[k] the maximum of a row of cells. */
static void xslice(double x, double h1, double h2, double *T, double *rowmax) {
  double t1 = x + h1, t2 = x + h2;
  double Dl = -(x * x - z2lo), Dh = z2up - x * x; /* below and above z^2 - x^2 */
  int inner = Dl > 0;
  /* The vertex is in the block if x (y - w) is in [t1, t2] (z^2 - x^2).  The error of these ends is
   * below 1e-9; 1e-6 is added, and a vertex that is taken too often does not harm the bound. */
  double lo = t1 > 0 ? t1 * Dl : t1 * Dh, hi = t2 > 0 ? t2 * Dh : t2 * Dl;
  const v4 P1 = _mm256_set1_pd(x * t1), P2 = _mm256_set1_pd(x * t2);
  const v4 m1 = _mm256_set1_pd(-(t1 * t1)), m2 = _mm256_set1_pd(-(t2 * t2));
  const v4 iz = _mm256_set1_pd(iz2up), Cu = _mm256_set1_pd(cup), Cl = _mm256_set1_pd(clo);
  const v4 zero = _mm256_setzero_pd(), vx = _mm256_set1_pd(x), vDl = _mm256_set1_pd(Dl);
  const v4 L = _mm256_set1_pd(lo - 1e-6), U = _mm256_set1_pd(hi + 1e-6);
  for (int k = 0; k <= NW; k++) {
    const v4 w = _mm256_set1_pd(W[k]), dw = _mm256_set1_pd((-dlo) * W[k]);
    double *S = SS + (long)k * LD;
    for (int j = 0; j <= NY; j += 4) {
      v4 y = _mm256_load_pd(Y + j), r = _mm256_sub_pd(y, w);
      v4 G1 = _mm256_add_pd(P1, r), G2 = _mm256_add_pd(P2, r);
      v4 a = _mm256_max_pd(_mm256_add_pd(_mm256_mul_pd(_mm256_mul_pd(G1, G1), iz), m1),
                           _mm256_add_pd(_mm256_mul_pd(_mm256_mul_pd(G2, G2), iz), m2));
      if (inner) {
        v4 xr = _mm256_mul_pd(vx, r);
        v4 in = _mm256_and_pd(_mm256_cmp_pd(xr, L, _CMP_GE_OQ), _mm256_cmp_pd(xr, U, _CMP_LE_OQ));
        a = _mm256_blendv_pd(a, _mm256_max_pd(a, _mm256_div_pd(_mm256_mul_pd(r, r), vDl)), in);
      }
      a = _mm256_sub_pd(a, y);
      v4 c = _mm256_blendv_pd(Cl, Cu, _mm256_cmp_pd(a, zero, _CMP_GT_OQ));
      _mm256_store_pd(S + j, _mm256_add_pd(_mm256_mul_pd(c, a), dw));
    }
  }
  for (int k = 0; k < NW; k++) {
    double *a = SS + (long)k * LD, *b = a + LD, *o = T + (long)k * LD;
    v4 mx = _mm256_set1_pd(-1e300);
    for (int j = 0; j < NY; j += 4) {
      v4 m = _mm256_max_pd(_mm256_max_pd(_mm256_load_pd(a + j), _mm256_loadu_pd(a + j + 1)),
                           _mm256_max_pd(_mm256_load_pd(b + j), _mm256_loadu_pd(b + j + 1)));
      _mm256_store_pd(o + j, m);
      mx = _mm256_max_pd(mx, m);
    }
    rowmax[k] = max4(mx);
  }
}

/* The bound for the block [h1, h2]. */
static double bound(double h1, double h2) {
  double *A = TA, *B = TB, *ra = rA, *rb = rB;
  const v4 vRS = _mm256_set1_pd(RS), zero = _mm256_setzero_pd(), vM = _mm256_set1_pd((double)M);
  const v4 iz = _mm256_set1_pd(iz2up), two = _mm256_set1_pd(2.0), four = _mm256_set1_pd(4.0);
  for (int k = 0; k < NW; k++) prof[k] = 0;
  xslice(X[0], h1, h2, A, ra);
  for (int i = 0; i < NX; i++) {
    xslice(X[i + 1], h1, h2, B, rb);
    double dx = X[i + 1] - X[i], away = 0;
    if (X[i] < 0) {
      double t = X[i + 1] + h2;
      if (t > 0) away = (-X[i]) * t;
    }
    double q0 = cup * (dx * dx) * 0.125;
    const v4 vq = _mm256_set1_pd(q0);
    for (int k = 0; k < NW; k++) {
      double g = W[k + 1] + away, most = q0 * (2.0 + (4.0 * g) * iz2up);
      double top = ra[k] > rb[k] ? ra[k] : rb[k];
      if (!(top + most > 0)) continue; /* R <= 0 in the whole row */
      const v4 vg = _mm256_set1_pd(g);
      double *a = A + (long)k * LD, *b = B + (long)k * LD;
      v4 sum = zero;
      for (int j = 0; j < NY; j += 4) {
        v4 gj = _mm256_max_pd(zero, _mm256_sub_pd(vg, _mm256_load_pd(Y + j)));
        v4 bend = _mm256_add_pd(two, _mm256_mul_pd(_mm256_mul_pd(four, gj), iz));
        v4 r = _mm256_add_pd(_mm256_max_pd(_mm256_load_pd(a + j), _mm256_load_pd(b + j)),
                             _mm256_mul_pd(vq, bend));
        v4 u = _mm256_ceil_pd(_mm256_mul_pd(r, vRS));
        u = _mm256_min_pd(_mm256_max_pd(u, zero), vM);
        v4 F = _mm256_i32gather_pd(FU, _mm256_cvttpd_epi32(u), 8);
        sum = _mm256_add_pd(sum, _mm256_mul_pd(F, _mm256_load_pd(MY + j)));
      }
      double q[4];
      _mm256_storeu_pd(q, sum);
      prof[k] += MX[i] * ((q[0] + q[1]) + (q[2] + q[3]));
    }
    double *t = A; A = B; B = t;
    t = ra; ra = rb; rb = t;
  }
  double s = TW;
  for (int k = 0; k < NW; k++) {
    prof[k] += TX + TY;
    if (prof[k] > 1) prof[k] = 1;
    s += MW[k] * prof[k];
  }
  return s;
}

int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: certv2 TABLES TARGET LOW HIGH\n"); return 1; }
  if (!__builtin_cpu_supports("avx2")) { fprintf(stderr, "no AVX2\n"); return 6; }
  dir = argv[1];
  double lo = atof(argv[3]), hi = atof(argv[4]);
  fesetround(FE_DOWNWARD);
  double target = atof(argv[2]);
  fesetround(FE_UPWARD);
  {
    volatile double one = 1, three = 3;
    if (!((one / three) * three > 1.0) || !(-((-one) / three) < one / three)) {
      fprintf(stderr, "the compiler or the processor does not round up\n");
      return 4;
    }
  }
  {
    volatile double a = 41.0 * 41.0, b = 20.0 * 20.0, K = 5;
    iz2up = b / a;
    z2up = a / b;
    z2lo = -((-a) / b);
    cup = 2 * (K - 1) / K;
    clo = -((-2 * (K - 1)) / K);
    dlo = -((-(K + 2)) / K);
  }
  long m;
  double *p = rd("x_g.bin", &m);
  NX = (int)p[0];
  if (m != 1 + (NX + 1) + NX + 1) return 3;
  X = p + 1; MX = X + NX + 1; TX = MX[NX];
  p = rd("y1_128.bin", &m);
  NY = (int)p[0];
  if (m != 1 + (NY + 1) + NY + 1) return 3;
  LD = (NY + 1 + 4 + 7) / 8 * 8;
  Y = aligned_alloc(64, 8 * (LD + 8));
  MY = aligned_alloc(64, 8 * (LD + 8));
  for (int j = 0; j < LD + 8; j++) { /* the padding repeats the last node, with mass 0 */
    Y[j] = p[1 + (j <= NY ? j : NY)];
    MY[j] = j < NY ? p[2 + NY + j] : 0;
  }
  TY = p[2 + 2 * NY];
  p = rd("w2_5_128.bin", &m);
  NW = (int)p[0];
  if (p[1] != 1 || m != 2 + (NW + 1) + NW + 1) return 3;
  W = p + 2; MW = W + NW + 1; TW = MW[NW];
  p = rd("F_2.bin", &m);
  M = (int)p[0]; RS = p[1];
  if (m != 2 + M + 1) return 3;
  FU = p + 2; FU[M] = 1.0;
  if (FU[0] != 0) return 3;
  for (int i = 0; i <= NX; i++)
    if (fabs(X[i] * X[i] - z2up) < 1e-7) { fprintf(stderr, "a node is too close to z\n"); return 5; }
  long size = (long)LD * (NW + 2);
  TA = aligned_alloc(64, 8 * size); TB = aligned_alloc(64, 8 * size); SS = aligned_alloc(64, 8 * size);
  for (long q = 0; q < size; q++) TA[q] = TB[q] = SS[q] = -1e300;
  prof = malloc(8 * (NW + 1)); rA = malloc(8 * (NW + 1)); rB = malloc(8 * (NW + 1));

  /* First partition: width 1/4 below 4, then the power of two at or below LOW END / 12. */
  static struct { double a, b; } stack[1 << 14];
  static double edge[1 << 12];
  int c = 0, top = 0;
  edge[c++] = lo;
  for (double e = lo; e < hi;) {
    e += e < 4 ? 0.25 : exp2(floor(log2(e / 12)));
    if (e > hi) e = hi;
    edge[c++] = e;
  }
  for (int i = c - 2; i >= 0; i--) { stack[top].a = edge[i]; stack[top++].b = edge[i + 1]; }
  long evaluations = 0, blocks = 0;
  double most = -1, a0 = 0, b0 = 0;
  printf("{\"interval\": [%.17g, %.17g], \"blocks\": [", lo, hi);
  while (top) {
    double a = stack[top - 1].a, b = stack[top - 1].b, v = bound(a, b);
    top--;
    evaluations++;
    if (v <= target) {
      printf("%s[%.17g, %.17g, %.17g]", blocks++ ? ", " : "", a, b, v);
      if (v > most) { most = v; a0 = a; b0 = b; }
    } else {
      double middle = 0.5 * (a + b);
      if (b - a <= 1.0 / 4096) { printf("]}\n"); fprintf(stderr, "no bound near %g\n", a); return 7; }
      stack[top].a = middle; stack[top++].b = b;
      stack[top].a = a; stack[top++].b = middle;
    }
  }
  printf("], \"evaluations\": %ld, \"max_upper_bound\": %.10f, \"attained_on\": [%.17g, %.17g]}\n",
         evaluations, most, a0, b0);
  return 0;
}
