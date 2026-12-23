# Unit squares in a square: s(k² − 8) = k for every integer k ≥ 24

Let s(n) be the side of the smallest square that contains n unit squares with disjoint interiors, rotation allowed. This repository contains a proof in Lean 4, certificates, and a second checker in exact integer arithmetic for

**s(k² − 8) = k for every integer k ≥ 24.**

So for k ≥ 24 no packing of k² − 8 unit squares beats the k × k grid, and s(n) = k for k² − 8 ≤ n ≤ k². The first cases are s(568) = 24, s(617) = 25 and s(668) = 26.

**Status, 24 December 2026.** Computer-assisted, not peer reviewed. The whole theorem is proved in Lean 4 (`lean/`):

```lean
theorem main (k : ℕ) (hk : 24 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 8) L} k
```

There is no `sorry` and no axiom of our own. Lean's kernel checks the mathematics. The finite computations run as compiled programs (`native_decide`). Their 54 results enter the proof as axioms, so for them the Lean compiler is trusted as well. A separate C program (`exact/`) checks the same certificates with other inequalities, which are proved by hand in [PROOF.md](PROOF.md).

For very large k the equality was known or reported before: for all sufficiently large k by a theorem of Karakuş without an explicit threshold, and for k ≥ 6.4·10⁹ by a preprint of Ryu without human peer review. See section 9 of [PROOF.md](PROOF.md).

## Files

| Path | Content |
|---|---|
| `lean/` | the proof in Lean 4; see [lean/README.md](lean/README.md) |
| `PROOF.md` | statement, certificates, hand proofs, bounds used by the C checker, runs, the Lean proof, limits |
| `k24_k25/cover_k24.txt`, `k24_k25/cover_k25.txt` | certificates for k = 24 and k = 25 (integers, to be divided by 2³²) |
| `k26_and_up/cover_c8.txt` | one certificate for every k ≥ 26 |
| `exact/verify_exact.c` | the C checker for all three certificates, integers only |
| `exact/verify_range.c` | second run for 26 ≤ k ≤ 100 that does not use the hand-proved edge lemma |
| `exact/test_exact.py`, `exact/test_exact.c` | tests of the bounds against exact rational values |
| `exact/*.log` | output of the runs and tests |
| `coq/` | earlier partial formalization in Coq, `gen_tables.py` (writes the certificates as Coq tables), `build.sh`, `build.log` |
| `k24_k25/verify_finite*.c`, `k26_and_up/verify_cover.c`, `k26_and_up/verify2.c`, with logs | earlier checkers in double precision, corrected on 23 December 2026 (PROOF.md, 6.4) |
| `k24_k25/test_slope.c` | test of that correction |
| `k26_and_up/check_sample.c`, `k26_and_up/check_lemma.c`, with logs | tests on random squares |

## Results

Lean (one core each, compiled code):

| Case | Searches | Time, one core | Result |
|---|---|---|---|
| every k ≥ 26 | 14 | 9,409 s | proved |
| k = 24 | 13 | 8,357 s | proved |
| k = 25 | 13 | 7,876 s | proved |

C program in exact integer arithmetic:

| Case | k² − total mass | Program | Bounds computed | Time | Result |
|---|---|---|---|---|---|
| every k ≥ 26 | 8.00400899… | `verify_exact.c` | 1,583,325,986 | 861 s, 4 cores | proved |
| k = 24 | 8.00500950… | `verify_exact.c` | 523,535,910 | 464 s, 2 cores | proved |
| k = 25 | 8.00190158… | `verify_exact.c` | 580,608,902 | 424 s, 2 cores | proved |
| 26 ≤ k ≤ 100, without the edge lemma | more than 8 | `verify_range.c` | 1,677,540,483 | 606 s, 4 cores | proved |

## Run the checks again

**Lean.** With [elan](https://github.com/leanprover/elan) installed:

```
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The build takes about 7.1 hours on one core. The searches run in parallel on several cores. `Axioms.lean` prints the axioms behind the theorem and fails if there is an unexpected one.

**C.** You need gcc with OpenMP on a 64-bit machine. The option `-fsanitize-undefined-trap-on-error` stops the program at the first overflow, so do not leave it out.

```
cd exact
FLAGS="-O3 -march=native -fopenmp -fsanitize=signed-integer-overflow,shift -fsanitize-undefined-trap-on-error"
gcc $FLAGS verify_exact.c -o verify_exact
./verify_exact ../k26_and_up/cover_c8.txt
./verify_exact ../k24_k25/cover_k24.txt
./verify_exact ../k24_k25/cover_k25.txt
gcc $FLAGS verify_range.c -o verify_range
./verify_range ../k26_and_up/cover_c8.txt 4076
```

A run has succeeded if its last line begins with `PROVED`.

Tests against exact rational values (certificate, number of boxes, seed), about 20 to 40 minutes each:

```
gcc -O2 -march=native -fopenmp -shared -fPIC test_exact.c -o test_exact.so
python3 test_exact.py ../k24_k25/cover_k24.txt 5000 1
```

**Coq.** With Coq 8.18 and MathComp-Analysis 1.0.0 (Ubuntu 24.04: `apt install coq libcoq-mathcomp-analysis libcoq-mathcomp-zify libcoq-mathcomp-algebra-tactics`), about 5 minutes:

```
bash coq/build.sh
```

## Credit

- Credit name: asa.jp
- The idea of one measure that has period 1 away from the walls and therefore serves all large k at once is that of [T-443](https://squaremath.org/result/t-443.html) (Vachharajani, after Karakuş and chelokot), which settled k² − 7 for every k ≥ 22. The measures here are of the same kind. They were computed from scratch, by linear and quadratic programming, and no file of T-443 was used.
- The Lean proof uses Mathlib. It uses no file of the earlier Lean proofs on square packing.
- The state of the problem was taken from [The Squares Project](https://squaremath.org/).

## Licence

MIT, see `LICENSE`.

## AI assistance

Claude (Anthropic, model Claude Opus 5.6) chose the target, found the measures, wrote the proofs, the programs and the text of this repository, and ran the checks. It worked autonomously at the request of the owner of this repository. The owner reviewed the earlier double-precision checkers with an independent program and found the error described in PROOF.md 6.4. No human has checked the proofs or the programs line by line.

## SHA-256

The sums of all files are in `SHA256SUMS`. Check them with `sha256sum -c SHA256SUMS`.
