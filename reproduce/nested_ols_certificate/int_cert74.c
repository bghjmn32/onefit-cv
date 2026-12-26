/* The bound of integer.py in C: the same 64-bit integers, the same result, much faster.
 *
 * With B = 2^18 and P = 2^30 the nodes are integers: X = u / 512, tau = d / 512, t = v / 512 with
 * v = u + d, and y - w = r / B with r = 16 (j^2 - k^2).  At a node, R <= S / (5 B) with
 *
 *     S = 8 M - 128 j^2 - 112 k^2,    M = ceil(400 (u v + r)^2 / (1681 B)) - v^2,
 *
 * and M = ceil(400 r^2 / (1681 B - 400 u^2)) at a vertex inside the block; see integer.py and the top
 * of certv2.c.  Every quotient is rounded up and every probability is a multiple of 1 / P that is not
 * below the entry of the table.  Doubles occur only while the tables are read, where the products
 * with powers of two are exact.
 *
 * For fixed X and w the maximum of R over the block is convex in y.  So the nodes of a row where S is
 * above a level, up to 8 for the rounding, are a piece at the left end and a piece at the right end.
 * What lies between them has F = 0 and is skipped, which does not change the sum.
 *
 *   gcc -O2 -fopenmp -o int_cert74 int_cert74.c -lm      (it works without -fopenmp as well)
 *   ./int_cert74 TABLES D1 D2 [D1 D2 ...]     blocks [D1 / 512, D2 / 512] of tau; prints for each
 *                                             the numerator over 2^30 of an upper bound of p(tau)
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t I;
#define P ((I)1 << 30)
#define ZB ((I)1681 << 18) /* 1681 B, where z^2 = 1681 / 400 */
#define CAP ((I)1 << 30)   /* F is 1 far below it */

static int NX, NY, NW, M;
static I *u, *mx, *my, *mw, *f, *j2, *rows, largest;
static int32_t *S[2];
static int *left[2], *right[2];

static void stop(const char *why) { fprintf(stderr, "%s\n", why); exit(3); }
static I up(I a, I b) { return (a + (b - 1)) / b; } /* ceil(a / b) for a >= 0, b > 0 */
static I max(I a, I b) { return a > b ? a : b; }
static I min(I a, I b) { return a < b ? a : b; }

static double *rd(const char *dir, const char *name, long *n) {
  char fn[4096];
  snprintf(fn, sizeof fn, "%s/%s", dir, name);
  FILE *file = fopen(fn, "rb");
  if (!file) { fprintf(stderr, "cannot open %s\n", fn); exit(2); }
  fseek(file, 0, SEEK_END);
  long b = ftell(file);
  rewind(file);
  double *p = malloc(b + 8);
  if (!p || b < 16 || fread(p, 1, b, file) != (size_t)b) exit(2);
  fclose(file);
  *n = b / 8;
  return p;
}

static I whole(double v, double factor) {
  double q = v * factor;
  if (q != floor(q) || fabs(q) > 1e15) stop("a node is not on the grid");
  return (I)q;
}

static I *masses(const double *v, int n) {
  I *out = malloc(8 * (size_t)n);
  for (int i = 0; i < n; i++) {
    if (!(v[i] >= 0 && v[i] <= 1.0000001)) stop("an entry is not a probability");
    out[i] = (I)ceil(v[i] * (double)P);
  }
  return out;
}

static void load(const char *dir) {
  long n;
  double *p = rd(dir, "x_g.bin", &n);
  NX = (int)p[0];
  if (n != 1 + (NX + 1) + NX + 1) stop("x_g.bin");
  u = malloc(8 * (size_t)(NX + 1));
  for (int i = 0; i <= NX; i++) u[i] = whole(p[1 + i], 512);
  mx = masses(p + NX + 2, NX + 1);
  p = rd(dir, "y1_128.bin", &n);
  NY = (int)p[0];
  if (n != 1 + (NY + 1) + NY + 1) stop("y1_128.bin");
  for (int j = 0; j <= NY; j++) if (whole(p[1 + j], 16384) != (I)j * j) stop("nodes of y");
  my = masses(p + NY + 2, NY + 1);
  p = rd(dir, "w2_5_128.bin", &n);
  NW = (int)p[0];
  if (n != 2 + (NW + 1) + NW + 1) stop("w2_5_128.bin");
  for (int k = 0; k <= NW; k++) if (whole(p[2 + k], 16384) != (I)k * k) stop("nodes of w");
  mw = masses(p + NW + 3, NW + 1);
  p = rd(dir, "F_2.bin", &n);
  M = (int)p[0];
  if (n != 2 + M + 1 || p[1] != 128 || p[2] != 0) stop("F_2.bin");
  f = masses(p + 2, M + 1);
  f[M] = P;
  j2 = malloc(8 * (size_t)(NY + 1));
  for (int j = 0; j <= NY; j++) j2[j] = (I)j * j;
  largest = 16 * max((I)NY * NY, (I)NW * NW);
  rows = malloc(8 * (size_t)NW);
  for (int s = 0; s < 2; s++) {
    S[s] = malloc(4 * (size_t)(NW + 1) * (NY + 1));
    left[s] = malloc(sizeof(int) * (size_t)(NW + 1));
    right[s] = malloc(sizeof(int) * (size_t)(NW + 1));
  }
}

typedef struct { I u, a1, a2, c1, c2, top, curve, low, high; } Node;

static Node node(I x, I d1, I d2) {
  I v1 = x + d1, v2 = x + d2, s = max(v1 * v1, v2 * v2);
  Node q = {x, x * v1, x * v2, ZB * (s - v1 * v1), ZB * (s - v2 * v2), s, ZB - 400 * x * x, 0, 0};
  q.low = v1 * q.curve; q.high = v2 * q.curve;
  return q;
}

/* S at a node.  The larger numerator over 1681 B has the larger quotient, so one division is enough. */
static inline I value(const Node *q, I yy, I kk) {
  I r = 16 * (yy - kk), g = q->a1 + r, h = q->a2 + r;
  I m = (max(400 * g * g + q->c1, 400 * h * h + q->c2) + (ZB - 1)) / ZB - q->top;
  if (q->curve > 0) {
    I place = 400 * q->u * r;
    if (place >= q->low && place <= q->high) m = max(m, up(400 * r * r, q->curve));
  }
  return 8 * m - 128 * yy - 112 * kk;
}

/* Row k at a node: S, cut to [-CAP, CAP], in the pieces [0, left) and (right, NY], and -CAP between
 * them, where S is at most ``level``. */
static void fill(int side, const Node *q, int k, I level) {
  int32_t *s = S[side] + (size_t)k * (NY + 1);
  I kk = (I)k * k;
  int j = 0, i = NY;
  for (; j <= NY; j++) {
    I v = value(q, j2[j], kk);
    if (v <= level - 8) break;
    s[j] = (int32_t)max(-CAP, min(CAP, v));
  }
  for (; i > j; i--) {
    I v = value(q, j2[i], kk);
    if (v <= level - 8) break;
    s[i] = (int32_t)max(-CAP, min(CAP, v));
  }
  left[side][k] = j; right[side][k] = i;
  for (; j <= i && j <= NY; j++) s[j] = -(int32_t)CAP;
}

/* Upper bound of what the curvature in X adds in a row of cells whose nodes are at most ``w``. */
static I bend(I du2, I w, I away) { return 2 * du2 + up(1600 * du2 * (16 * w + away), ZB); }

static void slice(int side, I x, I d1, I d2, I widest) {
  Node q = node(x, d1, d2);
  I away = -u[0] * (-u[0] + d2);
#pragma omp parallel for schedule(static, 8)
  for (int k = 0; k <= NW; k++) fill(side, &q, k, -bend(widest, (I)(k + 1) * (k + 1), away));
}

static I bound(I d1, I d2) {
  I widest = 0;
  for (int i = 0; i <= NX; i++) {
    I far = max(llabs(u[i] * (u[i] + d1)), llabs(u[i] * (u[i] + d2))) + largest;
    if (far > 145000000) stop("tau is too large for 64-bit integers"); /* the numerators stay below 2^63 */
    if (i) widest = max(widest, (u[i] - u[i - 1]) * (u[i] - u[i - 1]));
  }
  memset(rows, 0, 8 * (size_t)NW);
  slice(0, u[0], d1, d2, widest);
  for (int i = 0; i < NX; i++) {
    int a = i & 1, b = 1 - a;
    slice(b, u[i + 1], d1, d2, widest);
    I du2 = (u[i + 1] - u[i]) * (u[i + 1] - u[i]);
    I away = max(0, -u[i]) * max(0, u[i + 1] + d2);
#pragma omp parallel for schedule(static, 8)
    for (int k = 0; k < NW; k++) {
      int l = 0, h = NY;
      for (int e = 0; e < 4; e++) {
        int side = e & 1 ? b : a, n = k + (e >> 1);
        if (left[side][n] > l) l = left[side][n];
        if (right[side][n] < h) h = right[side][n];
      }
      if (l == 0 && h == NY) continue;
      const int32_t *p = S[a] + (size_t)k * (NY + 1), *q = p + NY + 1;
      const int32_t *r = S[b] + (size_t)k * (NY + 1), *s = r + NY + 1;
      I kk = (I)(k + 1) * (k + 1), most = bend(du2, kk, away), sum = 0;
      for (int j = 0; j < NY; j++) {
        if (j == l && h > l) j = h; /* no positive value at the nodes between the two pieces */
        if (j == NY) break;
        int32_t v = p[j] > p[j + 1] ? p[j] : p[j + 1], w = q[j] > q[j + 1] ? q[j] : q[j + 1];
        int32_t x = r[j] > r[j + 1] ? r[j] : r[j + 1], y = s[j] > s[j + 1] ? s[j] : s[j + 1];
        v = v > w ? v : w; x = x > y ? x : y; v = v > x ? v : x;
        if (v + most <= 0) continue;
        I g = max(16 * (kk - j2[j]) + away, 0);
        I top = (I)v + 2 * du2 + (1600 * du2 * g + (ZB - 1)) / ZB;
        if (top <= 0) continue;
        sum += f[min((top + 10239) / 10240, M)] * my[j];
      }
      rows[k] += mx[i] * up(sum, P);
    }
  }
  I total = 0;
  for (int k = 0; k < NW; k++) total += mw[k] * min(up(rows[k], P) + mx[NX] + my[NY], P);
  return up(total, P) + mw[NW];
}

int main(int argc, char **argv) {
  if (argc < 4 || argc % 2) { fprintf(stderr, "usage: int_cert74 TABLES D1 D2 [D1 D2 ...]\n"); return 1; }
  load(argv[1]);
  for (int i = 2; i < argc; i += 2) {
    I d1 = strtoll(argv[i], NULL, 10), d2 = strtoll(argv[i + 1], NULL, 10);
    if (d1 < 0 || d2 <= d1 || d2 > 1 << 15) stop("not a block of [0, 64]");
    printf("%lld\n", (long long)bound(d1, d2));
    fflush(stdout);
  }
  return 0;
}
