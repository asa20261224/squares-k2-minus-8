import SqCheck.Checker
/-! Tests of the pattern that is periodic along the walls. `T` is the table for `K = 27`; the shifted cells 168, …, 203 belong to its three central columns. -/
namespace SqCover

/-- density of the pattern in column `i` and row `k`: the columns of the unit cell at 156, continued with period 12 -/
def pgN (T : Tab) (k i : Nat) : Nat := at' T.g T.s (180 + i % 12) k
/-- the same for the line `y = 12 j` -/
def plN (T : Tab) (j i : Nat) : Nat := at' T.ld T.s j (180 + i % 12)
/-- density of the vertical lines -/
def pvN (T : Tab) (k : Nat) : Nat := at' T.ld T.s 13 k
def sum12 (f : Nat → Nat) : Nat := ((List.range 12).map f).sum
/-- mass of one period of row `k` -/
def prN (T : Tab) (k : Nat) : Nat := sum12 (pgN T k)
/-- twice the first moment of row `k` over the period that begins with cell `u` -/
def muN (T : Tab) (k u : Nat) : Nat := sum12 fun m => (2 * m + 1) * pgN T k (u + m)
/-- contribution of the vertical lines at a grid point -/
def vnodeN (a b u : Nat) : Int := if u % 12 = 0 then -(12 * (a : Int)) else (12 - ((u % 12 : Nat) : Int)) * ((b : Int) - a)
/-- twice the first order term at a grid point -/
def nodeN (T : Tab) (j u : Nat) : Int :=
  (muN T (12 * j + 36) u : Int) - muN T (12 * j + 24) u + 2 * vnodeN (pvN T (12 * j + 24)) (pvN T (12 * j + 36)) u

/-- constants for `rowOK`: twice the smallest first order term, the smallest drop of the horizontal lines, and maxima -/
def rowNum (T : Tab) (j : Nat) : Int × Nat × Nat × Nat × Nat :=
  let us := List.range 12
  let mx (f : Nat → Nat) := us.foldl (fun a u => max a (f u)) 0
  let s (u : Nat) : Int := plN T (j + 1) u
  let κ := us.foldl (fun a u => min a (min (nodeN T j u - 12 * s u) (nodeN T j (u + 1) - max (12 * s u) (max (12 * s (u + 1)) (24 * s u - 12 * s (u + 1)))))) (2 ^ 60)
  let sh := mx (plN T (j + 1))
  let σ := if j = 0 then prN T (12 * j + 35) + pvN T (12 * j + 35) + 6 * sh else us.foldl (fun a u => min a (plN T j u - plN T (j + 1) u)) (2 ^ 60)
  (κ, σ, mx (pgN T (12 * j + 24)), mx (pgN T (12 * j + 36)), sh)

/-- the conditions for the squares close to the line `y = 12 j` -/
def rowOK (T : Tab) (j : Nat) : Bool :=
  let (κ, σ, bh, bh', sh) := rowNum T j
  144 * T.sc ≤ sum12 (fun k => prN T (12 * j + 24 + k)) + sum12 (fun k => pvN T (12 * j + 24 + k)) + sum12 (plN T (j + 1)) &&
  prN T (12 * j + 24) + pvN T (12 * j + 24) ≤ prN T (12 * j + 36) + pvN T (12 * j + 36) &&
  ((List.range 12).all fun u =>
    pgN T (12 * j + 24) u ≤ bh && pgN T (12 * j + 36) u ≤ bh' && plN T (j + 1) u ≤ sh && (j = 0 || plN T (j + 1) u + σ ≤ plN T j u) &&
    κ + 12 * plN T (j + 1) u ≤ nodeN T j u && κ + 12 * plN T (j + 1) u ≤ nodeN T j (u + 1) && κ + 12 * plN T (j + 1) (u + 1) ≤ nodeN T j (u + 1) &&
    κ + 24 * plN T (j + 1) u - 12 * plN T (j + 1) (u + 1) ≤ nodeN T j (u + 1)) &&
  2 * (6 * ((prN T (12 * j + 35) : Int) + pvN T (12 * j + 35)) + 144 * bh + 144 * pvN T (12 * j + 24) + 73 * sh + bh' + pvN T (12 * j + 36)) ≤ 1100 * κ &&
  prN T (12 * j + 35) + pvN T (12 * j + 35) + 6 * sh ≤ 1100 * σ

/-- the pattern as a lower bound of the table, drops across the lines `y = 12 j` -/
def perOK (T : Tab) : Bool :=
  T.K = 27 && T.s = 372 &&
  ((List.range 27).all fun i => (List.range 182).all fun k => pgN T k (167 + i) ≤ at' T.g T.s (167 + i) k) &&
  ((List.range 13).all fun j => (List.range 27).all fun i => plN T j (167 + i) ≤ at' T.ld T.s j (167 + i)) &&
  ((List.range 3).all fun I => (List.range 182).all fun k => pvN T k ≤ at' T.ld T.s (12 + I) k) &&
  ((List.range 13).all fun j => (List.range 12).all fun i => pgN T (12 * j + 24) i ≤ pgN T (12 * j + 23) i) &&
  ((List.range 13).all fun j => pvN T (12 * j + 24) ≤ pvN T (12 * j + 23))

/-- periodicity and symmetry of the central columns, and density at least 1 in the centre; used for the passage to larger containers -/
def midOK (T : Tab) : Bool :=
  ((List.range 204).all fun k =>
    ((List.range 36).all fun i => at' T.g T.s (168 + i) k = at' T.g T.s (168 + i % 12) k) &&
    ((List.range 12).all fun u => at' T.g T.s (168 + (11 - u)) k = at' T.g T.s (168 + u) k) &&
    (k < 24 || at' T.g T.s 168 k ≤ at' T.g T.s 167 k) &&
    ((List.range 4).all fun I => at' T.ld T.s (12 + I) k = at' T.ld T.s 12 k)) &&
  ((List.range 13).all fun I =>
    ((List.range 36).all fun k => at' T.ld T.s I (168 + k) = at' T.ld T.s I (168 + k % 12)) &&
    ((List.range 12).all fun u => at' T.ld T.s I (168 + (11 - u)) = at' T.ld T.s I (168 + u)) && at' T.ld T.s I 168 ≤ at' T.ld T.s I 167) &&
  ((List.range 13).all fun i => (List.range 13).all fun k => T.sc ≤ at' T.g T.s (167 + i) (167 + k))

/-- the total mass of the container of side `K = 24 + x` is a polynomial in `x`; it is less than `K² - 8` -/
def totOK (T : Tab) : Bool :=
  let sum (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum
  let g (i k : Nat) : Nat := at' T.g T.s i k
  let A (J : Nat) : Nat := sum 144 fun q => at' T.ld T.s J (24 + q)
  let B (J : Nat) : Nat := sum 12 fun v => at' T.ld T.s J (168 + v)
  4 * sum 144 (fun p => sum 144 fun q => g (24 + p) (24 + q)) + 8 * sum 11 (fun J => A (J + 1)) + 4 * A 12 < 568 * (144 * T.sc) &&
  2 * sum 144 (fun p => sum 12 fun v => g (24 + p) (168 + v)) + 2 * sum 12 (fun u => sum 144 fun q => g (168 + u) (24 + q)) + 4 * sum 11 (fun J => B (J + 1)) + 4 * A 12 + 2 * B 12
    ≤ 48 * (144 * T.sc) &&
  sum 12 (fun u => sum 12 fun v => g (168 + u) (168 + v)) + 2 * B 12 ≤ 144 * T.sc

end SqCover
