"""test_exact.py -- compares the integer bounds of verify_exact.c with exact values (rational arithmetic) of mu(Q) - 1.
   python3 test_exact.py certificate boxes seed
   Part 1: random boxes of all sizes. Part 2: boxes that the search accepts. Part 3 (COVER files): random squares in the region of the edge lemma.
   In parts 1 and 2 every bound must be at most the exact value at every tested point of the box; in part 3 the exact value must not be negative."""
import ctypes, random, sys, time
from fractions import Fraction as Fr
from itertools import accumulate
D = __file__.rsplit("/", 1)[0] if "/" in __file__ else "."
L = ctypes.CDLL(D + "/test_exact.so"); i64 = ctypes.c_int64; L.t_info.restype = i64
cert, trials, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); random.seed(seed)
c = L.t_load(cert.encode()); n, N, NJ, UM, LU, LD, fin = [L.t_info(k) for k in range(7)]
g = (i64 * (n * n))(); lt = (i64 * ((N + 1) * n))(); L.t_tables(g, lt); F, M = 48, 50; ONE = 1 << F
CUM = [[0] + list(accumulate(lt[I * n + k] for k in range(n))) for I in range(N + 1)]
def clip(P, a, b, c0):                                   # part of the polygon with a x + b y <= c0
    R = []
    for i, p in enumerate(P):
        q = P[(i + 1) % len(P)]; fp = a * p[0] + b * p[1] - c0; fq = a * q[0] + b * q[1] - c0
        if fp <= 0: R.append(p)
        if fp * fq < 0: t = fp / (fp - fq); R.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return R
def area(P): return sum(P[i - 1][0] * P[i][1] - P[i][0] * P[i - 1][1] for i in range(len(P))) / 2
def Phi(I, z): z = min(max(z, Fr(0)), Fr(n)); k = min(int(z), n - 1); return CUM[I][k] + lt[I * n + k] * (z - k)
def value(x, y, u):                                      # exact mu(Q) - 1 in ticks; x, y in cells, u = tan(tilt/2), all rational
    c, s = 12 * (1 - u * u) / (1 + u * u), 24 * u / (1 + u * u); P = [(x, y + c), (x + s, y), (x + s + c, y + s), (x + c, y + s + c)]; tot = Fr(0)
    for i in range(int(x), min(n - 1, int(x + s + c)) + 1):
        A = clip(clip(P, 1, 0, i + 1), -1, 0, -i)
        if len(A) < 3: continue
        lo, hi = min(p[1] for p in A), max(p[1] for p in A)
        for j in range(int(lo), min(n - 1, int(hi)) + 1):
            if g[i * n + j]: B = clip(clip(A, 0, 1, j + 1), 0, -1, -j); tot += g[i * n + j] * area(B) if len(B) > 2 else 0
    for a in (P, [(p[1], p[0]) for p in P]):             # lines x = I, then lines y = I
        for I in range(1, N):
            X = 12 * I; z = [p[1] for p in a if p[0] == X]
            for i in range(4):
                p, q = a[i - 1], a[i]
                if (p[0] - X) * (q[0] - X) < 0: z.append(p[1] + (X - p[0]) * (q[1] - p[1]) / (q[0] - p[0]))
            if z: tot += Phi(I, max(z)) - Phi(I, min(z))
    return tot * 4096
def points(b, m):
    for r in range(m):
        t = (Fr(1, 2),) * 3 if r == 0 else [Fr(random.choice((0, 1))) for _ in range(3)] if r < 3 else [Fr(random.randrange(1025), 1024) for _ in range(3)]
        yield [Fr(b[2 * e]) + t[e] * (b[2 * e + 1] - b[2 * e]) for e in range(3)]
def check(b, bounds, m=5):
    global bad, near
    top = max(bounds)
    if top <= -(1 << 60): return
    lo = min(value(p[0] / ONE, p[1] / ONE, p[2] / (1 << M)) for p in points(b, m)); near = min(near, lo - top)
    if top > lo: bad += 1; print("VIOLATION", b, bounds, float(lo))
t0 = time.time(); bad = 0; near = 1 << 90
for tr in range(trials):
    size = 2.0 ** random.uniform(-26, 0); wx, wy = [max(4, int(size * 2.0 ** random.uniform(-9, 0) * ONE)) for _ in "xy"]; wu = max(4, int(size * 2.0 ** random.uniform(-9, 0) * (1 << M) / 24)); xy = []
    for _ in "xy": xy.append(max(0, random.randrange(NJ) * 12 * ONE + random.choice((-1, 0, 1)) * int(random.random() * size * ONE)) if random.random() < .35 else random.randrange(12 * NJ * 4096) * (ONE >> 12))
    r = random.random(); u0 = 0 if r < .25 else int(2.0 ** random.uniform(-22, -2) * (1 << M)) if r < .6 else random.randrange(UM - 4); u1 = min(UM, u0 + wu)
    b = [xy[0], xy[0] + wx, xy[1], xy[1] + wy, u0, u1]; o = (i64 * 3)(); L.t_bound((i64 * 6)(*b), o); check(b, list(o))
print("part 1: %d random boxes, violations %d, smallest (exact value - bound) = %.1f ticks, %.0f s" % (trials, bad, float(near), time.time() - t0), flush=True)
t0 = time.time(); bad = 0; near = 1 << 90; k = 0; big = (i64 * 7000)()
while k < trials:
    i, j, r = random.randrange(NJ), random.randrange(NJ), random.randrange(144 * 27)
    if not fin and i == j == NJ - 1: continue
    m = L.t_accepted(i, j, r, random.randrange(1 << 40), random.choice((3, 30, 300)), 12, big); assert m >= 0
    for e in range(m): b = big[7 * e:7 * e + 7]; k += 1; check(b[:6], [b[6]])
print("part 2: %d accepted boxes, violations %d, smallest (exact value - bound) = %.1f ticks, %.0f s" % (k, bad, float(near), time.time() - t0), flush=True)
if not fin:
    t0 = time.time(); low = None
    for tr in range(trials):
        u = Fr(random.randrange(1, 1 << 30), 1 << 30) ** random.choice((1, 1, 3)) * LU / (1 << M); d = Fr(random.randrange(-(1 << 30), (1 << 30) + 1), 1 << 30) * random.choice((Fr(LD, ONE), 12 * 2 * u)); d = max(-Fr(LD, ONE), min(Fr(LD, ONE), d))
        j = random.randrange(12); d = abs(d) if j == 0 else d; x = Fr(143) + 13 * Fr(random.randrange(1 << 30), 1 << 30) if random.random() < .5 else random.randrange(143, 156) + random.choice((-1, 1)) * 24 * u * Fr(random.randrange(1 << 20), 1 << 20)
        x = max(x, Fr(143)); v = value(x, 12 * j + d, u) if tr % 2 else value(12 * j + d, x, u); low = v if low is None else min(low, v); assert v >= 0, (x, j, d, u)
    print("part 3: %d squares in the region of the edge lemma, none below 1; smallest value %.1f ticks, %.0f s" % (trials, float(low), time.time() - t0))
