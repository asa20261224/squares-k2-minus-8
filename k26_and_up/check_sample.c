/* check_sample.c -- builds the measure on all of (0,K)^2 from the certificate and tests mu(Q) >= 1 directly on random unit squares.
 *   Not a proof: it checks that symmetry and periodicity are used correctly.
 *   gcc -O3 -march=native -fopenmp check_sample.c -o check_sample -lm ;  ./check_sample cover_c8.txt K count
 * Evaluation is by polygon clipping only. No symmetry, periodicity or restriction of the tilt is used: centre and direction are drawn from
 * the whole container. One quarter of the samples searches near the smallest values found so far. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int nm, q, K, n; static long long SC; static long long *B; static double *A, *L; /* A[n*n] area density, L[(K+1)*n]: line x=I over cell v (same for y=I by symmetry) */
static double clip(const double (*V)[2], double x0, double x1, double y0, double y1) { double P[12][2], R[12][2]; int m = 4; memcpy(P, V, 64); for (int e = 0; e < 4; e++) { int k = 0, ax = e / 2; double b = e == 0 ? x0 : e == 1 ? x1 : e == 2 ? y0 : y1, sg = e % 2 ? -1 : 1; for (int i = 0; i < m; i++) { double *a = P[i], *c = P[(i + 1) % m], da = sg * (a[ax] - b), dc = sg * (c[ax] - b); if (da >= 0) { R[k][0] = a[0]; R[k][1] = a[1]; k++; } if (da * dc < 0) { double t = da / (da - dc); R[k][0] = a[0] + t * (c[0] - a[0]); R[k][1] = a[1] + t * (c[1] - a[1]); k++; } } m = k; if (m < 3) return 0; memcpy(P, R, sizeof(double) * 2 * m); } double s = 0; for (int i = 0; i < m; i++) s += P[i][0] * P[(i + 1) % m][1] - P[(i + 1) % m][0] * P[i][1]; return 0.5 * s; }
/* length of {p: line, inside the square with centre (cx,cy), axes (c,s),(-s,c)} in the cell [a,b] of the line */
static double seg(double cx, double cy, double c, double s, int vert, double J, double a, double b) { for (int e = 0; e < 2; e++) { double ux = e ? -s : c, uy = e ? c : s; double k = vert ? uy : ux, m0 = vert ? ux * (J - cx) - uy * cy : uy * (J - cy) - ux * cx; if (fabs(k) < 1e-15) { if (fabs(m0) > 0.5) return 0; continue; } double p = (-0.5 - m0) / k, r = (0.5 - m0) / k; if (p > r) { double z = p; p = r; r = z; } if (p > a) a = p; if (r < b) b = r; } return b > a ? b - a : 0; }
static double mu(double cx, double cy, double t) { double c = cos(t), s = sin(t), w = 0.5 * (fabs(c) + fabs(s)), r = 0, V[4][2]; for (int i = 0; i < 4; i++) { double a = (i == 0 || i == 3) ? -0.5 : 0.5, b = i < 2 ? -0.5 : 0.5; V[i][0] = cx + a * c - b * s; V[i][1] = cy + a * s + b * c; }
  int i0 = (int)floor((cx - w) * q), i1 = (int)floor((cx + w) * q), j0 = (int)floor((cy - w) * q), j1 = (int)floor((cy + w) * q); if (i0 < 0) i0 = 0; if (j0 < 0) j0 = 0; if (i1 > n - 1) i1 = n - 1; if (j1 > n - 1) j1 = n - 1; double h = 1.0 / q;
  for (int i = i0; i <= i1; i++) for (int j = j0; j <= j1; j++) r += clip(V, i * h, (i + 1) * h, j * h, (j + 1) * h) * A[(long)i * n + j];
  for (int I = (int)ceil(cx - w); I <= cx + w; I++) if (I > 0 && I < K) for (int j = j0; j <= j1; j++) r += seg(cx, cy, c, s, 1, I, j * h, (j + 1) * h) * L[(long)I * n + j]; for (int I = (int)ceil(cy - w); I <= cy + w; I++) if (I > 0 && I < K) for (int i = i0; i <= i1; i++) r += seg(cx, cy, c, s, 0, I, i * h, (i + 1) * h) * L[(long)I * n + i]; return r; }
int main(int argc, char **argv) { FILE *f = fopen(argv[1], "r"); K = atoi(argv[2]); long M = atol(argv[3]); char tag[16]; if (!f || fscanf(f, "%15s %d %d %lld", tag, &nm, &q, &SC) != 4) return 2; int T = nm + 1, bs = q * q + 2 * q; B = calloc((size_t)T * T * bs, 8);
  for (int a = 0; a < T; a++) for (int b = 0; b <= a; b++) { int x, y; if (fscanf(f, "%15s %d %d", tag, &x, &y) != 3) return 2; for (int k = 0; k < bs; k++) if (fscanf(f, "%lld", &B[((long)a * T + b) * bs + k]) != 1) return 2; } n = K * q; A = calloc((size_t)n * n, 8); L = calloc((size_t)(K + 1) * n, 8); double mass = 0, h = 1.0 / q;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { int bi = i / q, bj = j / q, u = i % q, v = j % q, mi = K - 1 - bi, mj = K - 1 - bj; int a = bi < mi ? bi : mi, b = bj < mj ? bj : mj; if (bi > mi) u = q - 1 - u; if (bj > mj) v = q - 1 - v; if (a > nm) a = nm; if (b > nm) b = nm; long long z = a >= b ? B[((long)a * T + b) * bs + u * q + v] : B[((long)b * T + a) * bs + v * q + u]; A[(long)i * n + j] = (double)z / SC; mass += A[(long)i * n + j] * h * h; }
  for (int I = 1; I < K; I++) for (int j = 0; j < n; j++) { int bj = j / q, v = j % q, mj = K - 1 - bj, a = I < K - I ? I : K - I, b = bj < mj ? bj : mj; if (bj > mj) v = q - 1 - v; if (a > nm) a = nm; if (b > nm) b = nm; long long z = a >= b ? B[((long)a * T + b) * bs + q * q + v] : B[((long)b * T + a) * bs + q * q + q + v]; L[(long)I * n + j] = (double)z / SC; mass += 2 * L[(long)I * n + j] * h; }
  printf("K=%d: total mass %.9f = K^2 - %.9f\n", K, mass, (double)K * K - mass); double best = 1e9, bp[3] = {0, 0, 0}; long neg = 0;
#pragma omp parallel
  { unsigned long long sd = 1234567ULL + 7919ULL * omp_get_thread_num(); double lb = 1e9, lp[3] = {K / 2.0, K / 2.0, 0};
#define RND (sd ^= sd << 13, sd ^= sd >> 7, sd ^= sd << 17, (sd >> 11) / 9007199254740992.0)
#pragma omp for reduction(+ : neg)
    for (long k = 0; k < M; k++) { double t, x, y, w; int loc = (k & 3) == 3; if (!loc) { t = RND * 2 * atan(1.0); if (RND < 0.3) t = pow(10, -6 * RND) * 0.3 * (RND < 0.5 ? -1 : 1); w = 0.5 * (fabs(cos(t)) + fabs(sin(t))); x = w + RND * (K - 2 * w); y = w + RND * (K - 2 * w); if (RND < 0.3) y = w + 1e-9 + RND * 1.5; if (RND < 0.3) y = K - y; } else { double g = pow(10, -1 - 3 * RND); t = lp[2] + g * (RND - 0.5); w = 0.5 * (fabs(cos(t)) + fabs(sin(t))); x = lp[0] + g * (RND - 0.5); y = lp[1] + g * (RND - 0.5); if (x < w) x = w; if (y < w) y = w; if (x > K - w) x = K - w; if (y > K - w) y = K - w; }
      double v = mu(x, y, t) - 1; if (v < -1e-9) neg++; if (v < lb) { lb = v; lp[0] = x; lp[1] = y; lp[2] = t; } }
#pragma omp critical
    if (lb < best) { best = lb; memcpy(bp, lp, 24); } }
  printf("  %ld squares over the whole container, all directions: smallest mu(Q)-1 = %.3e at centre (%.6f, %.6f), tilt %.6f; below -1e-9: %ld\n", M, best, bp[0], bp[1], bp[2], neg); return neg > 0; }
