/* verify_finite.c -- checker for a covering-measure certificate for one single K
 *
 *   gcc -O3 -march=native -fopenmp verify_finite.c -o verify_finite -lm ;  ./verify_finite cert.txt
 *
 * Certificate: the first line is "FINITE K q SC". Then follow the area density A[u][v] of the lower-left quarter (u,v = 0..Kq/2-1, one value
 * per cell of side 1/q) and the line density L[I][v] of the lines x = 1,...,floor(K/2) (one value per piece of length 1/q). All values are
 * integers, to be divided by SC. The rest follows from the symmetries (left-right, up-down, diagonal).
 * Checks: [1] non-negative and symmetric
 *         [2] total mass (exact integer arithmetic) and the largest c with total mass < K^2-c
 *         [3] the evaluator: polygon clipping compared with the fast evaluation on random squares (all of (0,K)^2, all directions)
 *         [4] mu(Q) >= 1 for every closed unit square Q in (0,K)^2 (branch and bound in three variables: position and tilt).
 *             Threshold: 1e-11 + (3e-15 + 2e-14*(hx+hy))/theta. The second term allows for rounding errors amplified by 1/theta.
 *             By symmetry only squares with centre in the lower-left quarter and tilt 0..45 degrees are needed.
 * Square Q(x,y,th): (x,y) is the lower left corner of the bounding box; the vertices are (x,y+c) (x+s,y) (x+s+c,y+s) (x+c,y+s+c).
 */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
static int N, n, NF = 1; static double q, h, off[2] = {0, 0}, SIDE; /* q = 1/h (real) */
#define LI(f, J) ((f) * (N + 2) + (J))
static double clip_area(const double (*V)[2], double x0, double x1, double y0, double y1) {
  double P[12][2], R[12][2]; int m = 4; for (int i = 0; i < 4; i++) { P[i][0] = V[i][0]; P[i][1] = V[i][1]; }
  for (int e = 0; e < 4; e++) { int k = 0; int ax = e >> 1; double b = e == 0 ? x0 : e == 1 ? x1 : e == 2 ? y0 : y1, sg = (e & 1) ? -1 : 1;
    for (int i = 0; i < m; i++) { double *a = P[i], *c = P[(i + 1) % m]; double da = sg * (a[ax] - b), dc = sg * (c[ax] - b);
      if (da >= 0) { R[k][0] = a[0]; R[k][1] = a[1]; k++; }
      if ((da > 0 && dc < 0) || (da < 0 && dc > 0)) { double t = da / (da - dc); R[k][0] = a[0] + t * (c[0] - a[0]); R[k][1] = a[1] + t * (c[1] - a[1]); R[k][ax] = b; k++; } }
    m = k; if (m < 3) return 0; memcpy(P, R, sizeof(double) * 2 * m); }
  double A = 0; for (int i = 0; i < m; i++) { double *a = P[i], *c = P[(i + 1) % m]; A += a[0] * c[1] - c[0] * a[1]; } return 0.5 * A; }
/* chord of the closed square with the line X=J (vert=1) or Y=J (vert=0): returns 0 if empty */
static int chord(double x, double y, double s, double c, int vert, double J, double *lo, double *hi) {
  if (vert) { double d = J - x; if (d < 0 || d > s + c) return 0; if (s < 1e-300) { *lo = y; *hi = y + 1; return 1; }
    *lo = d <= s ? y + c - d * c / s : y + (d - s) * s / c; *hi = d <= c ? y + c + d * s / c : y + s + c - (d - c) * c / s; return *hi >= *lo; }
  double d = J - y; if (d < 0 || d > s + c) return 0; if (s < 1e-300) { *lo = x; *hi = x + 1; return 1; }
  *lo = d <= c ? x + (c - d) * s / c : x + (d - c) * c / s; *hi = d <= s ? x + s + d * c / s : x + s + c - (d - s) * s / c; return *hi >= *lo; }
/* ------------------------------------------------------------------ evaluator */
static double *D, *P, *Jx0, *Jx1, *Jy0, *Jy1, *LV, *SV;
#define DD(i, j) D[(long)(i) * n + (j)]
int cov_set(const double *A, const double *L) { long m = (long)n * n; free(D); free(P); free(Jx0); free(Jx1); free(Jy0); free(Jy1); free(LV); free(SV);
  D = malloc(m * 8); P = malloc((long)n * (n + 1) * 8); Jx0 = calloc(m, 8); Jx1 = calloc(m, 8); Jy0 = calloc(m, 8); Jy1 = calloc(m, 8); LV = calloc((long)NF * (N + 2) * n, 8); SV = calloc((long)NF * (N + 2) * (n + 1), 8);
  for (long k = 0; k < m; k++) D[k] = A[k] - 1;
  for (int j = 0; j < n; j++) { double a = 0; P[(long)j * (n + 1)] = 0; for (int i = 0; i < n; i++) { a += DD(i, j) * h; P[(long)j * (n + 1) + i + 1] = a; } }
#pragma omp parallel for schedule(static)
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int e = -1; e <= 1; e++) { double a = DD(i, j), u; long k = (long)i * n + j;
        if (j + e >= 0 && j + e < n) { if (i > 0 && (u = fabs(DD(i - 1, j + e) - a)) > Jx0[k]) Jx0[k] = u; if (i < n - 1 && (u = fabs(DD(i + 1, j + e) - a)) > Jx1[k]) Jx1[k] = u; }
        if (i + e >= 0 && i + e < n) { if (j > 0 && (u = fabs(DD(i + e, j - 1) - a)) > Jy0[k]) Jy0[k] = u; if (j < n - 1 && (u = fabs(DD(i + e, j + 1) - a)) > Jy1[k]) Jy1[k] = u; } }
  for (int I = 0; I < NF * (N + 2); I++) { double a = 0; for (int k = 0; k < n; k++) { LV[(long)I * n + k] = L[(long)I * n + k]; a += L[(long)I * n + k] * h; SV[(long)I * (n + 1) + k + 1] = a; } }
  return 0; }
static inline double S(int I, double z) { if (I < 0 || z <= 0) return 0; int k = (int)(z * q); if (k >= n) return SV[(long)I * (n + 1) + n]; return SV[(long)I * (n + 1) + k] + LV[(long)I * n + k] * (z - k * h); }
/* integrals along a directed edge a->b (unit length, parameter 0..1): Iy=int P dy, I=int D, K=int D t, aI=int |D|, J=int (possible change of D under a shift by (rx,ry)) */
typedef struct { double Iy, I, K, aI, J; } Eg;
static inline double part(double a, double b, double r) { double l = a < b ? a : b, g = a < b ? b : a; return g <= r ? 1 : l >= r ? 0 : (r - l) / (g - l); }
static Eg edge(double xa, double ya, double xb, double yb, double rx, double ry) { Eg e = {0, 0, 0, 0, 0}; double dx = xb - xa, dy = yb - ya, t = 0; int i = (int)(xa * q), j = (int)(ya * q); if (i > n - 1) i = n - 1; if (j > n - 1) j = n - 1;
  for (int g = 0; g < 300 && t < 1; g++) { double tx = dx > 1e-15 ? ((i + 1) * h - xa) / dx : dx < -1e-15 ? (i * h - xa) / dx : 2, ty = dy > 1e-15 ? ((j + 1) * h - ya) / dy : dy < -1e-15 ? (j * h - ya) / dy : 2, u = tx < ty ? tx : ty; if (u > 1) u = 1; if (u < t) u = t;
    if (u > t) { double a = DD(i, j), l = u - t, x1 = xa + dx * t - i * h, x2 = xa + dx * u - i * h, y1 = ya + dy * t - j * h, y2 = ya + dy * u - j * h; long k = (long)i * n + j;
      e.Iy += (y2 - y1) * (P[(long)j * (n + 1) + i] + a * 0.5 * (x1 + x2)); e.I += a * l; e.K += a * 0.5 * (u * u - t * t); e.aI += fabs(a) * l;
      e.J += l * (Jx0[k] * part(x1, x2, rx) + Jx1[k] * part(h - x1, h - x2, rx) + Jy0[k] * part(y1, y2, ry) + Jy1[k] * part(h - y1, h - y2, ry)); }
    t = u; if (t >= 1) break; if (tx <= ty) i += dx > 0 ? 1 : -1; else j += dy > 0 ? 1 : -1; if (i < 0 || j < 0 || i >= n || j >= n) break; }
  return e; }
/* area part int_Q D : value, gradient g[3], bound v[3] of the variation of the gradient over the box */
static double area(double x, double y, double t, double hx, double hy, double ht, double *g, double *v) { double c = cos(t), s = sin(t), rx = hx + ht, ry = hy + ht;
  Eg a = edge(x, y + c, x + s, y, rx, ry), b = edge(x + s, y, x + s + c, y + s, rx, ry), d = edge(x + s + c, y + s, x + c, y + s + c, rx, ry), e = edge(x + c, y + s + c, x, y + c, rx, ry);
  if (g) { g[0] = c * (d.I - a.I) + s * (b.I - e.I); g[1] = s * (d.I - a.I) + c * (e.I - b.I); g[2] = s * s * a.I - a.K + s * c * b.I - b.K + c * c * d.I - d.K + (1 - s * c) * e.I - e.K;
    double q1 = a.J + d.J, q2 = b.J + e.J, z = ht * (a.aI + b.aI + d.aI + e.aI); v[0] = (c + ht) * q1 + (s + ht) * q2 + z; v[1] = (s + ht) * q1 + (c + ht) * q2 + z; v[2] = q1 + q2 + z; }
  return a.Iy + b.Iy + d.Iy + e.Iy; }
static double line_mass(double x, double y, double t) { double s = sin(t), c = cos(t), r = 0; for (int vf = 0; vf < 2 * NF; vf++) { int vert = vf & 1, fm = vf >> 1; double o = (vert ? x : y) - off[fm]; for (int J = (int)floor(o) + 1; J <= o + s + c + 1e-15; J++) { double lo, hi; if (J >= 0 && J <= N && chord(x, y, s, c, vert, J + off[fm], &lo, &hi)) r += S(LI(fm, J), hi) - S(LI(fm, J), lo); } } return r; }
double cov_point(double x, double y, double t) { return area(x, y, t, 0, 0, 0, NULL, NULL) + line_mass(x, y, t); }
void cov_points(long m, const double *x, const double *y, const double *t, double *o) {
#pragma omp parallel for schedule(static, 1024)
  for (long i = 0; i < m; i++) o[i] = cov_point(x[i], y[i], t[i]); }
/* ------------------------------------------------------------------ box bounds */
typedef struct { double x, y, t, hx, hy, ht; } Box;
/* pairing bound for the lines (good for small tilt): min over w of S_a(Hi(w))-S_b(Lo(w)), see report */
typedef struct { double Y0, Y1, c0, c1, s0, s1, sc0, d0, d1, t2; } Pr;
static inline double Hi(const Pr *p, double w) { double a = w + p->d0, l = p->Y0 + p->s0; if (a < l) a = l; double o = w - (p->Y0 + p->sc0 - p->d1), b = p->Y0 + p->sc0 - (o > 0 ? o * p->t2 : 0); if (b < p->Y0 + p->c0) b = p->Y0 + p->c0; return a < b ? a : b; }
static inline double Lo(const Pr *p, double w) { double a = w < p->Y1 + p->c1 ? w : p->Y1 + p->c1, o = p->Y1 - w, b = p->Y1 + (o > 0 ? o * p->t2 : 0); if (b > p->Y1 + p->s1) b = p->Y1 + p->s1; return a > b ? a : b; }
static double pairmin(int a, int b, double w0, double w1, const Pr *p) { if (a < 0 && b < 0) return 0; double m = 1e300, u;
#define TRY(w) { double _w = (w); if (_w >= w0 && _w <= w1) { u = S(a, Hi(p, _w)) - S(b, Lo(p, _w)); if (u < m) m = u; } }
  double wT = p->Y0 + p->sc0 - p->d1, ws = wT + (p->d1 - p->d0) / (1 + p->t2), lo = w0 > p->Y1 ? w0 : p->Y1, hi = w1 < ws ? w1 : ws; TRY(w0); TRY(w1); TRY(p->Y1); TRY(ws); TRY(wT); TRY(p->Y0 + p->s0 - p->d0); TRY(p->Y1 + p->c1);
  if (lo < hi) { for (int k = (int)(lo * q); k * h < hi; k++) TRY(k * h); for (int k = (int)((lo + p->d0) * q); k * h - p->d0 < hi; k++) TRY(k * h - p->d0); } return m; }
static double lines_pair(double X0, double X1, double Y0, double Y1, double t0, double t1) { double c0 = cos(t1), c1 = cos(t0), s0 = sin(t0), s1 = sin(t1), k1 = t0 > 0 ? c1 / s0 : 1e200, k0 = t1 > 0 ? c0 / s1 : 1e200, r = 0; Pr p = {Y0, Y1, c0, c1, s0, s1, s0 + c1, tan(0.5 * t0), tan(0.5 * t1), tan(t1) * tan(t1)};
  for (int fm = 0; fm < NF; fm++) { double f = off[fm]; p.Y0 = Y0; p.Y1 = Y1;
    int a = (int)floor(X0 - f), b = (int)floor(X1 - f + s1 + c0 + 1e-12); for (int j = a; j <= b; j++) { double u = X0 - f - j, v = X1 - f - j; int ja = j + 1 <= b && j + 1 >= 0 && j + 1 <= N ? LI(fm, j + 1) : -1, jb = j > a && j >= 0 && j <= N ? LI(fm, j) : -1; r += pairmin(ja, jb, Y0 + c0 + (u >= 0 ? u * k0 : u * k1), Y1 + c1 + (v >= 0 ? v * k1 : v * k0), &p); }
    p.Y0 = X0; p.Y1 = X1; a = (int)floor(Y0 - f); b = (int)floor(Y1 - f + s1 + c0 + 1e-12); for (int i = a; i <= b; i++) { double u = i + f - Y1, v = i + f - Y0; int ia = i > a && i >= 0 && i <= N ? LI(fm, i) : -1, ib = i + 1 <= b && i + 1 >= 0 && i + 1 <= N ? LI(fm, i + 1) : -1; r += pairmin(ia, ib, X0 + s0 - p.d0 + (u >= 0 ? u * k0 : u * k1), X1 + s1 - p.d1 + (v >= 0 ? v * k1 : v * k0), &p); } }
  return r; }
/* combined first order bound: gradient of area and lines added before taking absolute values */
typedef struct { double v, g[3], rem; } Fz;
static void term(int I, int sg, const Fz *z, const Box *b, double *val, double *G, double *err, double *w) { double zq = z->v * q; int k = zq < 0 ? -1 : zq >= n ? n : (int)zq; /* -1: below the line, n: above it */ const double *L = LV + (long)I * n; double T = k >= 0 && k < n ? L[k] : 0; *val += sg * S(I, z->v); for (int i = 0; i < 3; i++) G[i] += sg * T * z->g[i];
  double r = fabs(z->g[0]) * b->hx + fabs(z->g[1]) * b->hy + fabs(z->g[2]) * b->ht + z->rem, e[2] = {0, 0};
  for (int dir = 0; dir < 2; dir++) for (int m = dir ? k - 1 : k + 1; m >= -1 && m <= n; m += dir ? -1 : 1) { double p = dir ? z->v - (m + 1) * h : m * h - z->v; if (p >= r) break; double l = m < 0 || m == n || r - p < h ? r - p : h, Tm = m >= 0 && m < n ? L[m] : 0, d = (sg > 0) == (dir == 0) ? T - Tm : Tm - T; if (d > 0) e[dir] += d * l; }
  double f = e[0] > e[1] ? e[0] : e[1]; *err += f + T * z->rem; if (f > 0) { w[0] += f * fabs(z->g[0]) * b->hx / r; w[1] += f * fabs(z->g[1]) * b->hy / r; w[2] += f * fabs(z->g[2]) * b->ht / r; } }
static double combined(const Box *b, double F, const double *gA, const double *vA, double *wout) { double tl = b->t - b->ht; if (tl < 0.5 * b->ht || tl <= 1e-9) return -1e18; double c = cos(b->t), s = sin(b->t), tn = s / c, ct = c / s, sl = sin(tl), i2 = 1 / (sl * sl), i3 = i2 / sl, s2 = s * s, c2 = c * c, ht = b->ht, m2 = 0.5 * ht * ht;
  struct { int J, opt, nu, nv; Fz u[2], v[2]; } L[16]; int nL = 0;
  for (int vf = 2 * NF - 1; vf >= 0; vf--) { int vert = vf & 1, fm = vf >> 1; double o = (vert ? b->x : b->y) - off[fm], base = vert ? b->y : b->x, ho = vert ? b->hx : b->hy; int gi = vert ? 0 : 1, gb = 1 - gi; double e = ho + ht;
    for (int J = (int)floor(o - ho) + 1, k = 0; J <= o + s + c + e && k < 4; J++) { if (J < 0 || J > N) continue; k++; double d = J - o, A = fabs(d) + ho, B = fabs(d - c) + e, Bs = fabs(d - s) + e; int nu = 0, nv = 0; L[nL].J = LI(fm, J); L[nL].opt = J <= o + ho || J >= o + s + c - e; Fz *z;
#define SET(ZV, GO, GT, RM) { z->v = ZV; z->g[gi] = GO; z->g[gb] = 1; z->g[2] = GT; z->rem = RM; }
      if (vert) { if (d <= s + e) { z = &L[nL].v[nv++]; SET(base + c - d * ct, ct, -s + d / s2, m2 * (1 + 2 * A * i3) + ht * ho * i2) } if (d >= s - e) { z = &L[nL].v[nv++]; SET(base + (d - s) * tn, -tn, d / c2 - s - s / c2, m2 * (4 * A + 5.25) + 2 * ht * ho) }
        if (d <= c + e) { z = &L[nL].u[nu++]; SET(base + c + d * tn, -tn, -s + d / c2, m2 * (1 + 4 * A) + 2 * ht * ho) } if (d >= c - e) { z = &L[nL].u[nu++]; SET(base + s + c - (d - c) * ct, ct, -s + (d - c) / s2, m2 * (1 + 1 / sl + 2 * B * i3) + ht * ho * i2) } }
      else { if (d <= c + e) { z = &L[nL].v[nv++]; SET(base + (c - d) * tn, tn, -s * tn + (c - d) / c2, m2 * (3.6 + 4 * B) + 2 * ht * ho) } if (d >= c - e) { z = &L[nL].v[nv++]; SET(base + (d - c) * ct, -ct, c - (d - c) / s2, m2 * (1 + 1 / sl + 2 * B * i3) + ht * ho * i2) }
        if (d <= s + e) { z = &L[nL].u[nu++]; SET(base + s + d * ct, -ct, c - d / s2, m2 * (1 + 2 * A * i3) + ht * ho * i2) } if (d >= s - e) { z = &L[nL].u[nu++]; SET(base + s + c - (d - s) * tn, tn, c - (d - s) / c2, m2 * (2.42 + 4 * Bs) + 2 * ht * ho) } }
      L[nL].nu = nu; L[nL].nv = nv; nL++; } }
  double base = F - b->hx * vA[0] - b->hy * vA[1] - ht * vA[2], best = -1e18; int ho = 0; for (int i = 0; i < nL; i++) ho |= L[i].opt;
  for (int inc = 0; inc <= ho; inc++) { int id[16], m = 0, nc = 1; for (int i = 0; i < nL; i++) if (!L[i].opt || inc) { id[m++] = i; nc *= L[i].nu * L[i].nv; } if (nc > 256) continue; double mn = 1e18, ww[3] = {0, 0, 0};
    for (int k = 0; k < nc; k++) { int r = k; double G[3] = {gA[0], gA[1], gA[2]}, val = 0, err = 0, w[3] = {0, 0, 0}; for (int i = 0; i < m; i++) { int a = id[i], u = r % L[a].nu; r /= L[a].nu; int v = r % L[a].nv; r /= L[a].nv; term(L[a].J, 1, &L[a].u[u], b, &val, G, &err, w); term(L[a].J, -1, &L[a].v[v], b, &val, G, &err, w); }
      double lb = base + val - err - b->hx * fabs(G[0]) - b->hy * fabs(G[1]) - ht * fabs(G[2]); if (lb < mn) { mn = lb; ww[0] = w[0] + b->hx * (fabs(G[0]) + vA[0]); ww[1] = w[1] + b->hy * (fabs(G[1]) + vA[1]); ww[2] = w[2] + ht * (fabs(G[2]) + vA[2]); } }
    if (mn > best) { best = mn; memcpy(wout, ww, 24); } }
  return best; }
static double bound(const Box *b, double *w, int *kind) { double g[3], v[3], F = area(b->x, b->y, b->t, b->hx, b->hy, b->ht, g, v), t0 = b->t - b->ht, x0 = b->x - b->hx, y0 = b->y - b->hy; if (t0 < 0) t0 = 0; if (x0 < 0) x0 = 0; if (y0 < 0) y0 = 0;
  double o = F - b->hx * (fabs(g[0]) + v[0]) - b->hy * (fabs(g[1]) + v[1]) - b->ht * (fabs(g[2]) + v[2]) + lines_pair(x0, b->x + b->hx, y0, b->y + b->hy, t0, b->t + b->ht); *kind = 0; double z = combined(b, F, g, v, w); if (z > o) { *kind = 1; return z; } return o; }
/* ------------------------------------------------------------------ branch and bound
 * mode 0: certify D>=acc on the start cell; mode 1: for every task box look for the smallest D-acc (separation).
 * finite container of side N: only squares whose bounding box centre lies in the lower left quarter are needed (symmetry) */
static int fin = 1;
static void split(const Box *b, int d, Box *u, Box *v) { *u = *v = *b; if (d == 0) { u->hx = v->hx = b->hx / 2; u->x -= u->hx; v->x += v->hx; } else if (d == 1) { u->hy = v->hy = b->hy / 2; u->y -= u->hy; v->y += v->hy; } else { u->ht = v->ht = b->ht / 2; u->t -= u->ht; v->t += v->ht; } }
static int outside(const Box *b) { if (!fin) return 0; double t = b->t - b->ht, w; if (t < 0) t = 0; w = sin(t) + cos(t); return b->x - b->hx + 0.5 * w > 0.5 * SIDE + 1e-12 || b->y - b->hy + 0.5 * w > 0.5 * SIDE + 1e-12; }
long cov_bb(int mode, int i, int j, int nsx, int nst, double acc, long maxbox, double hmin, double *out, int maxout, double *st) { double tm = atan(1.0), worst = 1e9; long tot = 0, over = 0; int no = 0, tasks = nsx * nsx * nst, stop = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : tot, over) reduction(min : worst)
  for (int k = 0; k < tasks; k++) { if (stop) continue; int cap = 2048, sp = 0, found = 0; Box *S_ = malloc(cap * sizeof(Box)); double hh = 0.5 / nsx, ht = 0.5 * tm / nst, gs = 0, bp[3] = {0, 0, 0}; Box b0 = {i + (k % nsx + 0.5) / nsx, j + (k / nsx % nsx + 0.5) / nsx, (k / (nsx * nsx) + 0.5) * tm / nst, hh, hh, ht}; S_[sp++] = b0; long cnt = 0;
    while (sp > 0) { Box b = S_[--sp]; if (outside(&b)) continue; double w[3]; int kind; double ac = mode ? acc : acc + (3e-15 + 2e-14 * (b.hx + b.hy)) / b.t; /* allowance for rounding, amplified by 1/tilt */ double lb = bound(&b, w, &kind) - ac, thr = mode && found ? 1.1 * gs - 1e-7 : 0; cnt++; if (lb >= thr) continue; double v = cov_point(b.x, b.y, b.t) - acc; if (v < worst) worst = v;
      if (mode && v < -1e-9 && (!found || v < gs)) { found = 1; gs = v; bp[0] = b.x; bp[1] = b.y; bp[2] = b.t; }
      if (cnt > maxbox || (b.hx < hmin && b.hy < hmin && b.ht < hmin) || (!mode && v < 0)) { over++; if (!mode) {
#pragma omp critical
          { if (no < maxout) { out[4 * no] = b.x; out[4 * no + 1] = b.y; out[4 * no + 2] = b.t; out[4 * no + 3] = v; no++; } else stop = 1; } }
        if (cnt > maxbox || stop) break; continue; }
      int d = -1; Box u, z; double hm = (b.hx > b.hy ? b.hx : b.hy); if (b.ht > hm) hm = b.ht; hm /= 1024; int ok[3] = {b.hx >= hm, b.hy >= hm, b.ht >= hm}; if (kind) { for (int e = 0; e < 3; e++) if (ok[e] && (d < 0 || w[e] > w[d])) d = e; } else { double bs = -1e18, A = thr + ac; for (int e = 0; e < 3; e++) { if (!ok[e]) continue; split(&b, e, &u, &z); double ww[3]; int kk; double p = bound(&u, ww, &kk), r = bound(&z, ww, &kk), sc = (p < A ? p : A) + (r < A ? r : A); cnt += 2; if (sc > bs) { bs = sc; d = e; } } }
      split(&b, d, &u, &z); if (sp + 2 >= cap) { cap *= 2; S_ = realloc(S_, cap * sizeof(Box)); } S_[sp++] = u; S_[sp++] = z; }
    free(S_); tot += cnt; if (mode && found) {
#pragma omp critical
      if (no < maxout) { out[4 * no] = bp[0]; out[4 * no + 1] = bp[1]; out[4 * no + 2] = bp[2]; out[4 * no + 3] = gs; no++; } } }
  st[0] = tot; st[1] = over; st[2] = worst; return no; }

typedef long long ll; typedef __int128 LL;
static void die(const char *m) { printf("NG: %s\n", m); exit(1); }
static double slow(double x, double y, double t, const double *A, const double *L) { double s = sin(t), c = cos(t), r = 0, V[4][2] = {{x, y + c}, {x + s, y}, {x + s + c, y + s}, {x + c, y + s + c}}; int i0 = (int)(x * q), i1 = (int)((x + s + c) * q), j0 = (int)(y * q), j1 = (int)((y + s + c) * q);
  for (int i = i0; i <= i1 && i < n; i++) for (int j = j0; j <= j1 && j < n; j++) r += clip_area(V, i * h, (i + 1) * h, j * h, (j + 1) * h) * A[(long)i * n + j];
  for (int vert = 0; vert < 2; vert++) { double o = vert ? x : y; for (int J = (int)floor(o) + 1; J <= o + s + c; J++) { double lo, hi; if (J < 1 || J >= N || !chord(x, y, s, c, vert, J, &lo, &hi)) continue; for (int k = (int)(lo * q); k * h < hi; k++) { double a = k * h > lo ? k * h : lo, b = (k + 1) * h < hi ? (k + 1) * h : hi; if (b > a) r += (b - a) * L[(long)J * n + k]; } } }
  return r - 1; }
int main(int argc, char **argv) { int K, qi; ll SC, z; char tag[16]; FILE *f = argc > 1 ? fopen(argv[1], "r") : NULL; if (!f || fscanf(f, "%15s %d %d %lld", tag, &K, &qi, &SC) != 4 || strcmp(tag, "FINITE") || (K * qi) % 2) die("header");
  N = K; n = K * qi; q = qi; h = 1.0 / qi; SIDE = K; int m = n / 2; ll *a = malloc((size_t)m * m * 8), *l = malloc((size_t)(K / 2 + 1) * m * 8); LL mass = 0;
  for (long k = 0; k < (long)m * m; k++) { if (fscanf(f, "%lld", &z) != 1 || z < 0) die("area entry"); a[k] = z; mass += (LL)4 * z; } for (int i = 0; i < m; i++) for (int j = 0; j < i; j++) if (a[(long)i * m + j] != a[(long)j * m + i]) die("diagonal symmetry");
  for (int I = 1; I <= K / 2; I++) for (int v = 0; v < m; v++) { if (fscanf(f, "%lld", &z) != 1 || z < 0) die("line entry"); l[(long)I * m + v] = z; mass += (LL)(2 * I == K ? 1 : 2) * 2 * 2 * qi * z; } fclose(f);
  printf("[1] K=%d q=%d scale=%lld: non-negative, symmetric  OK\n", K, qi, SC);
  LL U = (LL)SC * qi * qi, G = (LL)K * K * U - mass; if (G <= 0) die("no gain"); int c = (int)((G - 1) / U); printf("[2] total mass = K^2 - G (exact), G = %lld / %lld = %.12f, c = %d  OK\n", (ll)G, (ll)U, (double)G / (double)U, c); fflush(stdout);
  double *A = malloc((size_t)n * n * 8), *L = calloc((size_t)(N + 2) * n, 8); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { int u = i < m ? i : n - 1 - i, v = j < m ? j : n - 1 - j; A[(long)i * n + j] = (double)a[(long)u * m + v] / (double)SC; }
  for (int I = 1; I < K; I++) for (int k = 0; k < n; k++) L[(long)I * n + k] = (double)l[(long)(I <= K / 2 ? I : K - I) * m + (k < m ? k : n - 1 - k)] / (double)SC; cov_set(A, L);
  unsigned long long sd = 88172645463325252ULL; double mxd = 0, mn = 1e9; for (int k = 0; k < 300000; k++) { double r[3]; for (int e = 0; e < 3; e++) { sd ^= sd << 13; sd ^= sd >> 7; sd ^= sd << 17; r[e] = (sd >> 11) / 9007199254740992.0; } double t = r[2] * 2 * atan(1.0), w = sin(t) + cos(t), x = r[0] * (K - w), y = r[1] * (K - w), v = slow(x, y, t, A, L); if (v < mn) mn = v; if (t <= atan(1.0)) { double d = fabs(v - cov_point(x, y, t)); if (d > mxd) mxd = d; } }
  printf("[3] 300000 random squares (whole container, all directions): smallest mu(Q)-1 = %.3e, fast vs direct evaluation differ by at most %.1e  OK\n", mn, mxd); if (mn < 0 || mxd > 1e-11) die("evaluation"); fflush(stdout);
  double T0 = omp_get_wtime(), tot = 0, worst = 1e9; long left = 0; int nsx = 16, nst = 32; while (0.5 / nsx + 0.5 * atan(1.0) / nst > 0.95 / qi) { nsx *= 2; nst *= 2; } /* power of two: box boundaries in x,y are exact doubles */
  for (int i = 0; i < (K + 1) / 2; i++) { for (int j = 0; j < (K + 1) / 2; j++) { double o[40], st[3]; cov_bb(0, i, j, nsx, nst, 1e-11, 2000000000L, 1e-12, o, 10, st); tot += st[0]; left += (long)st[1]; if (st[2] < worst) worst = st[2]; if (st[1] > 0) { printf("    start cell (%d,%d): unresolved %ld, e.g. x=%.12f y=%.12f theta=%.12f value %.3e\n", i, j, (long)st[1], o[0], o[1], o[2], o[3]); fflush(stdout); } } printf("    start column %2d done: boxes so far %.3e, smallest mu(Q)-1 at box centres %.3e, %.0f s\n", i, tot, worst, omp_get_wtime() - T0); fflush(stdout); }
  if (left) { printf("NG: %ld boxes unresolved\n", left); return 1; } printf("[4] mu(Q)>=1 for every closed unit square: OK  (boxes %.4e, %.0f s)\nVERIFIED: s(%d^2-%d) = s(%d) = %d\n", tot, omp_get_wtime() - T0, K, c, K * K - c, K); return 0; }
