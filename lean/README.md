# Lean 4 proof of s(k² − 8) = k for every integer k ≥ 24

The main theorem is in `SqCover/Main.lean`:

```lean
theorem main (k : ℕ) (hk : 24 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 8) L} k
```

`Packs n L` says that n unit squares, rotated in any way and with disjoint interiors, fit in the square [0, L]². So the theorem says: k² − 8 unit squares fit in a square of side k, and in no smaller one. The file also contains

```lean
theorem main_range {k n : ℕ} (hk : 24 ≤ k) (h1 : k ^ 2 - 8 ≤ n) (h2 : n ≤ k ^ 2) : IsLeast {L : ℝ | Packs n L} k
theorem side_eq    {k n : ℕ} (hk : 24 ≤ k) (h1 : k ^ 2 - 8 ≤ n) (h2 : n ≤ k ^ 2) : side n = k
```

where `side n` is the infimum of all L with `Packs n L`.

## What has to be read to trust the statement

Only the two definitions at the top of `SqCover/Packing.lean` (`unitSquare` and `Packs`, eight lines) and the three theorems above. As a check of the first definition, the lemma `unitSquare_eq_image` below them says that `unitSquare c θ` is the square [−1/2, 1/2]², turned by the angle θ and then moved by c.

## What is trusted

- There is no `sorry` and no axiom of our own.
- The mathematics is checked by Lean's kernel. It uses Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
- The finite computations are run as compiled programs, with the tactic `native_decide`. Every use adds one axiom, which says that a certain program returned `true`. The complete list is in `axioms.txt`; `Axioms.lean` prints it. For these steps the Lean compiler, the C compiler that comes with Lean, the GMP library and the computer are trusted in addition to the kernel.
- The certificate files are not trusted. The theorem does not mention them. If they did not have the required properties, a computation would return `false` and the build would fail.

Two theorems show where the border lies. `isLeast_of_tests` (`SqCover/Theorem.lean`, for one side K) and `isLeast_large` (`SqCover/LargeTheorem.lean`, for all K ≥ 26) say: if these finitely many tests return `true`, then the smallest side is K. Both use the three standard axioms only.

A second type checker has confirmed the kernel's part. [nanoda](https://github.com/ammkrn/nanoda_lib) 0.4.31, written in Rust, checked `isLeast_of_tests` and `isLeast_large` together with everything that they use from Mathlib (39,035 declarations), with the three standard axioms only. With the 54 results of the computations as additional axioms it also checked `main`, `main_range` and `side_eq` (39,609 declarations). The configurations and the output are in `external/`. Both programs below came with the Lean 4.37.1 distribution used here:

```
lake env leanexport SqCover.LargeTheorem SqCover.Theorem -- SqCover.isLeast_large SqCover.isLeast_of_tests > conditional.export
nanoda_bin external/nanoda_conditional.json
lake env leanexport SqCover.Main -- SqCover.main SqCover.main_range SqCover.side_eq > main.export
nanoda_bin external/nanoda_main.json
```

## Build

You need [elan](https://github.com/leanprover/elan). Lean 4.37.1 and Mathlib v4.37.1 are then installed by the first command.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` runs all computations again. The proofs take a few minutes. The 40 searches take about 7.1 hours in total on one core of an Intel Xeon at 2.1 GHz, and they run in parallel on several cores. Each needs about 350 MB of memory.

| Case | Files | Searches | Time, one core |
|---|---|---|---|
| k = 24 | `SqCover/K24/` | 13 | 8,357 s, 319 to 911 s each |
| k = 25 | `SqCover/K25/` | 13 | 7,876 s, 304 to 835 s each |
| every k ≥ 26 | `SqCover/K27/` | 14 | 9,409 s, 267 to 917 s each |

To check only the mathematics, without the searches, build the two conditional theorems. This takes about five minutes:

```
lake build SqCover.Theorem SqCover.LargeTheorem
```

## How the proof works

Lengths are measured in cells of side 1/12. A certificate gives a density to every cell and to every piece of length 1/12 of the integer lines. Let μ be the measure with these densities.

1. **From measures to packings** (`Lower`). If every unit square in the open container (0, K)² has measure at least 1 and the total mass is less than n, then n unit squares do not fit in a square of side less than K. A unit square that is slightly enlarged contains a unit square with slope σ ∈ [−1, 1], σ ≠ 0. So upright squares need no separate treatment.
2. **Symmetry** (`Symm`, `Unit`). It is enough to look at slopes τ ∈ (0, 1] and centres in the lower left quarter of the container.
3. **Charts** (`Chart`, `Cover`). The square is {α ≤ x + τy ≤ α + ℓ, β ≤ y − τx ≤ β + ℓ} with ℓ = 12√(1 + τ²). Either an integer line x = J crosses the square from the bottom edge to the top edge, or two neighbouring lines x = J, x = J + 1 cut off the left and the right corner. The same holds for the lines y = J′. This gives four kinds of charts for every (J, J′), each with three coordinates, one of which is the slope.
4. **Lower bound on a box of a chart** (`Pinwheel`, `Area…`, `Edge…`, `Corner`, `Lines`, `AddLine`, `Bound`, `Final`). The area part compares the square with a fixed reference square: the difference is bounded below by one integral along each of the four edges (pinwheel inequality), and each integral is linear in the coordinates up to an error that comes from the jumps of the density. The mass on a line is a difference of two values of a cumulative function, which is linearized at both ends of the chord. The sum is a function of the coordinates whose sign on the whole box follows from its sign at the eight corners.
5. **Search** (`Search`, `Excl`). A box is accepted if the bound is not negative, or if it contains no square of the chart. Otherwise it is halved. `checkRow T R n J` runs the search for all charts with given J. All numbers in it are integers.
6. **All K ≥ 26.** The pattern of densities has period 1 along the walls, and some upright squares there have measure exactly 1. Almost upright squares near them (slope at most 1/1100, lowest corner within 1/24 of an integer line) are treated by a separate theorem, `strip_place` (`Period`, `Strip…`). In the centre the density is at least 1 (`Centre`). `Wall` combines these with the search in the container of side 27. `Shift`, `Large` and `Reduce` carry the result over to every K ≥ 26 by a translation, and `Total` computes the total mass for every K.

The search is not a translation of the C program in `../exact/`. It uses other coordinates and other inequalities, so the two check each other. Both use the same certificates and the same symmetries.

## Files

| Path | Content |
|---|---|
| `SqCheck/Checker.lean` | the checker: tables, bound, search, tests of the tables |
| `SqCheck/Tables.lean`, `SqCheck/Data24.lean`, `SqCheck/Data25.lean` | build the tables from the certificates; nothing here has to be proved, because the tests are applied to the finished tables |
| `SqWall/` | the same for the pattern of K ≥ 26 (table for K = 27), and the tests of the pattern |
| `SqCover/` | the proofs |
| `SqCover/K24/`, `SqCover/K25/`, `SqCover/K27/` | the searches, one file for each J, so that they can run in parallel |
| `certificates/` | copies of the three certificates |
| `Axioms.lean`, `axioms.txt` | list of the axioms, and a test that there are no others |
| `external/` | the check with nanoda |
| `build.log` | output of the build, with the time of every search |
