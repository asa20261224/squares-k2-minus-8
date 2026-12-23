/* test_slope.c -- compares the first-order model of one end of a chord with the exact cumulative line mass at random points.
 * gcc -O2 -fopenmp -DPROG='"verify_finite.c"'   -DTERM=term   -DENDP=Fz -DHSET='h=1./q'  test_slope.c -o t -lm
 * gcc -O2 -fopenmp -DPROG='"verify_finite_b.c"' -DTERM=addend -DENDP=Lz -DHSET='hc=1./q' test_slope.c -o t -lm
 * The program is correct if the model never lies above the exact value. */
#define main prog_main
#include PROG
#undef main
int main(void) {
  N = 3; q = 12; n = 36; HSET; LV = calloc((N + 2) * n, 8); SV = calloc((N + 2) * (n + 1), 8); srand48(7);
  for (int I = 1; I < N; I++) for (int k = 0; k < n; k++) { LV[I * n + k] = drand48() < 0.2 ? 0 : 2 * drand48(); SV[I * (n + 1) + k + 1] = SV[I * (n + 1) + k] + LV[I * n + k] / q; }
  long bad[2][3] = {{0}}, tot[2][3] = {{0}}; double worst[2][3] = {{0}};
  for (long it = 0; it < 4000000; it++) { int I = 1 + (int)(drand48() * (N - 1)), sg = drand48() < 0.5 ? 1 : -1; Box b; memset(&b, 0, sizeof b); b.hx = 0.05 * drand48(); b.hy = 0.05 * drand48(); b.ht = 0.05 * drand48();
    ENDP z; z.v = drand48() < 0.7 ? (drand48() < 0.5 ? 0.3 * (drand48() - 0.7) : N + 0.3 * (drand48() - 0.3)) : N * drand48(); z.g[0] = 4 * drand48() - 2; z.g[1] = drand48() < 0.5 ? 1 : 4 * drand48() - 2; z.g[2] = 4 * drand48() - 2; z.rem = 0.01 * drand48();
    double val = 0, G[3] = {0, 0, 0}, err = 0, w[3] = {0, 0, 0}, d[3] = {b.hx * (2 * drand48() - 1), b.hy * (2 * drand48() - 1), b.ht * (2 * drand48() - 1)}, rho = z.rem * (2 * drand48() - 1);
    if (drand48() < 0.5) { for (int e = 0; e < 3; e++) d[e] = (d[e] > 0 ? 1 : -1) * (e == 0 ? b.hx : e == 1 ? b.hy : b.ht); rho = rho > 0 ? z.rem : -z.rem; }
    TERM(I, sg, &z, &b, &val, G, &err, w); double model = val - err + G[0] * d[0] + G[1] * d[1] + G[2] * d[2], x = z.v + z.g[0] * d[0] + z.g[1] * d[1] + z.g[2] * d[2] + rho, truth = sg * S(I, x);
    int c = z.v < 0 ? 0 : z.v >= N ? 2 : 1, s = sg > 0; tot[s][c]++; if (model > truth + 1e-12) { bad[s][c]++; if (model - truth > worst[s][c]) worst[s][c] = model - truth; } }
  for (int s = 1; s >= 0; s--) for (int c = 0; c < 3; c++) printf("%s end, centre value %s: %8ld tests, model above the exact value %7ld times, by at most %.3g\n", s ? "upper" : "lower", c == 0 ? "below 0     " : c == 1 ? "inside      " : "above SIDE  ", tot[s][c], bad[s][c], worst[s][c]);
  return 0; }
