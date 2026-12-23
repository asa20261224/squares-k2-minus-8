/* test_exact.c -- access to the functions of verify_exact.c for test_exact.py:  gcc -O2 -march=native -fopenmp -shared -fPIC test_exact.c -o test_exact.so */
#define NO_MAIN
#include "verify_exact.c"
int t_load(const char *name) { char tag[16]; long long sc; int qq, a; FILE *f = fopen(name, "r"); if (!f || fscanf(f, "%15s %d %d %lld", tag, &a, &qq, &sc) != 4) return -1; SC = sc; int c;
  if (!strcmp(tag, "COVER")) { finite = 0; nm = a; N = nm + 4; n = N * q; c = load_cover(f); NJ = nm + 1; } else { finite = 1; N = KK = a; c = load_finite(f); NJ = (N + 1) / 2; } fclose(f); tables(); UMAX = isqrt2(); fflush(stdout); return c; }
i64 t_info(int k) { return k == 0 ? n : k == 1 ? N : k == 2 ? NJ : k == 3 ? UMAX : k == 4 ? LU : k == 5 ? LD : finite; }
void t_tables(i64 *G, i64 *L) { for (i64 i = 0; i < (i64)n * n; i++) G[i] = g[i]; for (int I = 1; I < N; I++) for (int k = 0; k < n; k++) L[(i64)I * n + k] = LT(I, k); }
/* the three bounds of one box: result of bound(), bound for small tilt, first-order bound */
void t_bound(const i64 *b, i64 *out) { Box B = {b[0], b[1], b[2], b[3], b[4], b[5]}; i64 w[3]; int kind; out[0] = bound(&B, w, &kind); Ctx k; out[1] = out[2] = FAIL; if (prepare(&B, &k)) { i64 ls = lines_small(&B, &k);
  if (ls != FAIL) out[1] = to64(k.F0 - SLACK + ls - hterm(k.hx, abs128(k.G[0]) + 1 + k.V[0], F) - hterm(k.hy, abs128(k.G[1]) + 1 + k.V[1], F) - hterm(k.ht, abs128(k.G[2]) + 1 + k.V[2], R)); out[2] = sat(first_order(&k, w)); } }
/* runs the search of verify_exact.c on start box (i, j, r) and keeps up to cap accepted boxes, each with probability 1/rate; returns their number */
static uint64_t rs; static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
int t_accepted(int i, int j, int r, uint64_t seed, int rate, int cap, i64 *out) {
  rs = seed * 2654435761u + 88172645463325252ull; int cx = r / (12 * 27), cy = r / 27 % 12, cu = r % 27, m = 0, sp = 0; static Box st[100000];
  st[sp++] = (Box){to64(12 * i + cx) << F, to64(12 * i + cx + 1) << F, to64(12 * j + cy) << F, to64(12 * j + cy + 1) << F, (i64)cu << (M - 6), min64(UMAX, to64(cu + 1) << (M - 6))};
  while (sp) { Box b = st[--sp]; if (outside(&b) || settled(&b)) continue; i64 w[3] = {0, 0, 0}; int kind; i64 lb = bound(&b, w, &kind);
    if (lb > 0) { if (m < cap && rnd() % rate == 0) { i64 *o = out + 7 * m++; o[0] = b.X0; o[1] = b.X1; o[2] = b.Y0; o[3] = b.Y1; o[4] = b.U0; o[5] = b.U1; o[6] = lb; } continue; }
    i64 h[3] = {b.X1 - b.X0, b.Y1 - b.Y0, 24 * ((b.U1 - b.U0) >> 2)}, hm = max64(h[0], max64(h[1], h[2])); if (hm < 16384) return -1; int d = -1; Box u, v; for (int e = 0; e < 3; e++) if (h[e] >= (hm >> 11) && (d < 0 || (kind ? w[e] > w[d] : h[e] > h[d]))) d = e;
    halve(&b, d, &u, &v); st[sp++] = u; st[sp++] = v; }
  return m; }
