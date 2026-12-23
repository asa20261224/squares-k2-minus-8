/* verify_range.c -- the case 26 <= K <= Kmax WITHOUT the edge lemma (Lemma 2 of PROOF.md). Integer arithmetic only.
 *
 *   gcc -O3 -march=native -fopenmp -fsanitize=signed-integer-overflow,shift -fsanitize-undefined-trap-on-error verify_range.c -o verify_range
 *   ./verify_range cover_c8.txt D [first_column last_column]
 *
 * D/2^32 (D a positive integer) is added to the area density of every cell outside the centre class (nm, nm). The upright squares along the walls,
 * which have measure exactly 1 in the certificate, then have measure 1 + D/2^32 up to small terms, and the branch and bound settles their
 * neighbourhood as well: the region of the edge lemma is not treated separately. The price is a mass that grows with K, so that the result holds
 * only up to some Kmax, which the program computes. The bounds are those of verify_exact.c; the search may use boxes of any shape. */
#define NO_MAIN
#include "verify_exact.c"
static void search_any(Box b0, Stat *s) {
  int cap = 256, sp = 0; Box *st = malloc(cap * sizeof(Box)); st[sp++] = b0;
  while (sp) {
    Box b = st[--sp]; if (settled(&b)) { s->special++; continue; }
    i64 w[3] = {0, 0, 0}; int kind; i64 lb = bound(&b, w, &kind); s->boxes++; if (lb > 0) { s->leaves++; if (lb < s->low) s->low = lb; continue; }
    i64 h[3] = {b.X1 - b.X0, b.Y1 - b.Y0, 24 * ((b.U1 - b.U0) >> 2)}, hm = max64(h[0], max64(h[1], h[2])); int d = -1; Box u, v;
    if (hm < 256 || s->open > 20) { s->open++; s->bad = b; s->badv = lb; continue; }
    int okd[3]; for (int e = 0; e < 3; e++) okd[e] = h[e] >= max64(64, hm >> 36);
    if (kind) { for (int e = 0; e < 3; e++) if (okd[e] && (d < 0 || w[e] > w[d])) d = e; }
    else { i128 bs = 0; for (int e = 0; e < 3; e++) if (okd[e]) { halve(&b, e, &u, &v); i64 ww[3]; int kk; i64 p = bound(&u, ww, &kk), r = bound(&v, ww, &kk); s->boxes += 2; i128 sc = (i128)min64(p, 1) + min64(r, 1); if (d < 0 || sc > bs) { bs = sc; d = e; } } }
    halve(&b, d, &u, &v); if (sp + 2 >= cap) { cap *= 2; st = realloc(st, cap * sizeof(Box)); } st[sp++] = u; st[sp++] = v;
  }
  free(st);
}
int main(int argc, char **argv) {
  char tag[16]; long long sc; int qq, a; FILE *f = argc > 2 ? fopen(argv[1], "r") : NULL; if (!f || fscanf(f, "%15s %d %d %lld", tag, &a, &qq, &sc) != 4 || strcmp(tag, "COVER") || a != 12 || qq != q || sc != (long long)1 << 32) die("cannot read the certificate");
  SC = sc; nm = a; N = nm + 4; n = N * q; NJ = nm + 1; if (load_cover(f) != 8) die("c"); fclose(f); i64 D = atoll(argv[2]); if (D < 1 || D > 1 << 20) die("D");
  /* K^2 - mass, computed for K = 26, ..., 29 with the raised densities; the number of raised cells is 144 (K^2 - (K-24)^2) */
  for (int x = 0; x <= nm; x++) for (int y = 0; y <= nm; y++) if (x < nm || y < nm) for (int u = 0; u < q * q; u++) BK(x, y, u / q, u % q) += D;
  i128 U = (i128)SC * q * q, G[4]; for (int K = 26; K < 30; K++) { i128 m = 0;
    for (int i = 0; i < K; i++) for (int j = 0; j < K; j++) { int x = cp(i < K - 1 - i ? i : K - 1 - i), y = cp(j < K - 1 - j ? j : K - 1 - j); for (int u = 0; u < q; u++) for (int v = 0; v < q; v++) m += BK(x, y, u, v); }
    for (int I = 1; I < K; I++) for (int j = 0; j < K; j++) { int x = cp(I < K - I ? I : K - I), y = cp(j < K - 1 - j ? j : K - 1 - j); for (int v = 0; v < q; v++) m += (i128)2 * q * LN(x, y, v); } G[K - 26] = (i128)K * K * U - m; }
  i128 st = G[0] - G[1]; if (st <= 0 || G[1] - G[2] != st || G[2] - G[3] != st || st != (i128)144 * 48 * D) die("K^2 - mass is not linear in K"); if (G[0] <= 8 * U) die("D is too large");
  i64 Kmax = to64(26 + (G[0] - 8 * U - 1) / st); LU = -1; /* no box is settled by the edge lemma */
  printf("density + %lld/2^32 outside the centre; K^2 - total mass > 8 for 26 <= K <= %lld; the edge lemma is not used\n", (long long)D, (long long)Kmax);
  tables(); UMAX = isqrt2(); int c0 = argc > 4 ? atoi(argv[3]) : 0, c1 = argc > 4 ? atoi(argv[4]) : NJ - 1; time_t t0 = time(NULL); i64 tb = 0, tl = 0, ts = 0, open = 0, low = INT64_MAX; const int NU = 27;
  for (int i = c0; i <= c1; i++) {
#pragma omp parallel for schedule(dynamic, 8) reduction(+ : tb, tl, ts, open) reduction(min : low)
    for (int k = 0; k < NJ * 144 * NU; k++) {
      int j = k / (144 * NU), r = k % (144 * NU), cx = r / (12 * NU), cy = r / NU % 12, cu = r % NU; if (i == nm && j == nm) continue;
      Box b = {to64(12 * i + cx) << F, to64(12 * i + cx + 1) << F, to64(12 * j + cy) << F, to64(12 * j + cy + 1) << F, (i64)cu << (M - 6), min64(UMAX, to64(cu + 1) << (M - 6))};
      Stat s = {0, 0, 0, 0, INT64_MAX, {0, 0, 0, 0, 0, 0}, 0}; search_any(b, &s); tb += s.boxes; tl += s.leaves; ts += s.special; open += s.open; low = min64(low, s.low);
      if (s.open) {
#pragma omp critical
        { printf("  open: x = %lld, y = %lld (2^-%d cell), u = %lld (2^-%d), bound %lld\n", (long long)s.bad.X0, (long long)s.bad.Y0, F, (long long)s.bad.U0, M, (long long)s.badv); fflush(stdout); }
      }
    }
    printf("start column %2d done: bounds %lld, accepted boxes %lld, special %lld, open %lld, %ld s\n", i, (long long)tb, (long long)tl, (long long)ts, (long long)open, (long)(time(NULL) - t0)); fflush(stdout);
  }
  if (open) die("open boxes"); printf("smallest accepted bound: %lld ticks of 1/(144*2^44)\n", (long long)low);
  if (c0 > 0 || c1 < NJ - 1) { printf("PARTIAL RUN: columns %d to %d accepted, no claim\n", c0, c1); return 0; }
  printf("PROVED: s(K^2-8) = K for every integer K with 26 <= K <= %lld\n", (long long)Kmax); return 0;
}
