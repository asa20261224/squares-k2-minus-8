/* check_lemma.c -- tests the edge lemma (PROOF.md, section 4) directly in quadruple precision. Not a proof: random samples only.
 *   gcc -O2 -fopenmp check_lemma.c -o check_lemma -lquadmath -lm ;  ./check_lemma cover_c8.txt samples_per_row
 * For every row j = 0..nm-1 it draws near-degenerate unit squares Q (tilt and height offset at most t1 = 2^-16, x0 in [nm-1/q, nm+1)),
 * computes mu(Q) from the certificate by polygon clipping and segment lengths, and reports the smallest (mu(Q)-1)/tan(tilt).
 * The samples concentrate on the critical places: x0 near a cell boundary and offsets comparable to the tilt.
 * It shares no code with the two checkers. */
#include <quadmath.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
typedef __float128 Q;
typedef long long ll;
static int nm, q, T, bs;
static ll SC, *B; /* block (a,b), a >= b: q*q area entries, q entries of the line x = a, q entries of the line y = b */
static int cp(int i) { return i < nm ? i : nm; }
static ll area(int i, int j) { int a = cp(i / q), b = cp(j / q), u = i % q, v = j % q; return a >= b ? B[((long)a * T + b) * bs + u * q + v] : B[((long)b * T + a) * bs + v * q + u]; }
static ll line(int I, int j) { int a = cp(I), b = cp(j / q), v = j % q; if (I < 1) return 0; return a >= b ? B[((long)a * T + b) * bs + q * q + v] : B[((long)b * T + a) * bs + q * q + q + v]; }
/* area of the convex quadrilateral V inside the cell [x0,x1] x [y0,y1] */
static Q clip(const Q (*V)[2], Q x0, Q x1, Q y0, Q y1) {
  Q P[12][2], R[12][2], s = 0; int m = 4; memcpy(P, V, sizeof(Q) * 8);
  for (int e = 0; e < 4; e++) {
    int k = 0, ax = e / 2; Q b = e == 0 ? x0 : e == 1 ? x1 : e == 2 ? y0 : y1, sg = e % 2 ? -1 : 1;
    for (int i = 0; i < m; i++) {
      Q *a = P[i], *c = P[(i + 1) % m], da = sg * (a[ax] - b), dc = sg * (c[ax] - b);
      if (da >= 0) { R[k][0] = a[0]; R[k][1] = a[1]; k++; }
      if ((da > 0 && dc < 0) || (da < 0 && dc > 0)) { Q t = da / (da - dc); R[k][0] = a[0] + t * (c[0] - a[0]); R[k][1] = a[1] + t * (c[1] - a[1]); R[k][ax] = b; k++; }
    }
    m = k; if (m < 3) return 0; memcpy(P, R, sizeof(Q) * 2 * m);
  }
  for (int i = 0; i < m; i++) s += P[i][0] * P[(i + 1) % m][1] - P[(i + 1) % m][0] * P[i][1];
  return s / 2;
}
/* length of the part of the line x = J (vert) or y = J inside V, cut to [a,b] */
static Q seg(const Q (*V)[2], int vert, Q J, Q a, Q b) {
  int ax = vert ? 0 : 1, o = 1 - ax; Q lo = 1e30Q, hi = -1e30Q;
  for (int i = 0; i < 4; i++) {
    const Q *p = V[i], *r = V[(i + 1) % 4]; Q d0 = p[ax] - J, d1 = r[ax] - J;
    if (d0 == 0) { if (p[o] < lo) lo = p[o]; if (p[o] > hi) hi = p[o]; }
    if ((d0 < 0 && d1 > 0) || (d0 > 0 && d1 < 0)) { Q z = p[o] + (r[o] - p[o]) * (d0 / (d0 - d1)); if (z < lo) lo = z; if (z > hi) hi = z; }
  }
  if (lo < a) lo = a; if (hi > b) hi = b;
  return hi > lo ? hi - lo : 0;
}
static Q mu(Q x, Q y, Q th) {
  Q s = sinq(th), c = cosq(th), h = 1.0Q / q, r = 0, V[4][2] = {{x, y + c}, {x + s, y}, {x + s + c, y + s}, {x + c, y + s + c}};
  int i0 = (int)floorq(x * q), i1 = (int)floorq((x + s + c) * q), j0 = (int)floorq(y * q), j1 = (int)floorq((y + s + c) * q);
  if (i0 < 0) i0 = 0; if (j0 < 0) j0 = 0;
  for (int i = i0; i <= i1; i++) for (int j = j0; j <= j1; j++) { ll z = area(i, j); if (z) r += clip(V, i * h, (i + 1) * h, j * h, (j + 1) * h) * z; }
  for (int I = (int)ceilq(x); I <= x + s + c; I++) for (int j = j0; j <= j1; j++) { ll z = line(I, j); if (z) r += seg(V, 1, I, j * h, (j + 1) * h) * z; }
  for (int I = (int)ceilq(y); I <= y + s + c; I++) for (int i = i0; i <= i1; i++) { ll z = line(I, i); if (z) r += seg(V, 0, I, i * h, (i + 1) * h) * z; }
  return r / SC;
}
int main(int ac, char **av) {
  FILE *f = ac > 2 ? fopen(av[1], "r") : NULL; char tag[16];
  if (!f || fscanf(f, "%15s %d %d %lld", tag, &nm, &q, &SC) != 4) { fprintf(stderr, "usage: %s cert.txt samples_per_row\n", av[0]); return 2; }
  long M = atol(av[2]); T = nm + 1; bs = q * q + 2 * q; B = calloc((size_t)T * T * bs, 8);
  for (int a = 0; a < T; a++) for (int b = 0; b <= a; b++) { int x, y; if (fscanf(f, "%15s %d %d", tag, &x, &y) != 3) return 2; for (int k = 0; k < bs; k++) if (fscanf(f, "%lld", &B[((long)a * T + b) * bs + k]) != 1) return 2; }
  Q t1 = ldexpq(1.0Q, -16), step = 1.0Q / q; int viol = 0; double low = 1e9;
  for (int j = 0; j < nm; j++) {
    double best[2] = {1e9, 1e9}, at[2][3] = {{0}};
#pragma omp parallel
    {
      unsigned long long sd = 88172645463325252ULL ^ (0x9E3779B97F4A7C15ULL * (omp_get_thread_num() + 1 + 64 * j));
#define RND (sd ^= sd << 13, sd ^= sd >> 7, sd ^= sd << 17, (sd >> 11) / 9007199254740992.0)
      double lb[2] = {1e9, 1e9}, la[2][3] = {{0}};
#pragma omp for reduction(+ : viol)
      for (long k = 0; k < M; k++) {
        Q th = t1 * (Q)pow(10, -4 * RND * RND), t = tanq(th), d, x; int neg = j > 0 && (k & 1); double ell = pow(10, -7 * RND) * 1.2;
        if (k % 5 == 4) d = t1 * (Q)RND; else d = (Q)ell * t;
        if (d > t1) d = t1; if (d == 0) d = t1 * 1e-6Q;
        double e = (double)(d / t);
        if (k % 3) { int m = (int)(RND * (q + 1)) - 1; double back = RND * 1.3 * ((double)t + (neg ? e : 0)); if (back > 1.0 / q) back *= RND; x = nm + m * step - (Q)back; if (RND < 0.2) x = nm + m * step + (Q)(RND * 2) * t; }
        else x = nm - step + (Q)RND * (1 + step);
        if (x < nm - step) x = nm - step; if (x >= nm + 1) x -= 1;
        Q v = mu(x, j + (neg ? -d : d), th) - 1; double r = (double)(v / t);
        if (v < -1e-28Q) viol++;
        if (r < lb[neg]) { lb[neg] = r; la[neg][0] = (double)(x - nm); la[neg][1] = (double)th; la[neg][2] = (double)(neg ? -d : d); }
      }
#pragma omp critical
      for (int g = 0; g < 2; g++) if (lb[g] < best[g]) { best[g] = lb[g]; memcpy(at[g], la[g], 24); }
    }
    printf("row %2d: offset > 0: min (mu-1)/tan(tilt) = %.4e at x0-%d = %.6f, tilt %.2e, offset %.2e", j, best[0], nm, at[0][0], at[0][1], at[0][2]);
    if (j) printf(" | offset < 0: %.4e at %.6f, %.2e, %.2e", best[1], at[1][0], at[1][1], at[1][2]);
    printf("\n"); fflush(stdout);
    for (int g = 0; g < 2; g++) if (best[g] < low) low = best[g];
  }
  printf("%ld squares per row: mu(Q) < 1 found %d times; smallest (mu-1)/tan(tilt) = %.4e\n", M, viol, low);
  return viol > 0;
}
