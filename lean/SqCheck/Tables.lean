import SqCheck.Checker
/-! Builds the tables of the checker from the numbers of a certificate. Nothing about this file has to be trusted or proved:
the tables are compared with the certificate afterwards. -/
namespace SqCover

def digits (s : String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut cur := 0
  let mut inside := false
  for c in s.toList do
    if '0' ≤ c ∧ c ≤ '9' then cur := cur * 10 + (c.toNat - 48); inside := true
    else if inside then out := out.push cur; cur := 0; inside := false
  if inside then out := out.push cur
  return out

def prefixes (s : Nat) (a : Nat → Nat → Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty (s * s)
  for i in [0:s] do
    let mut acc := 0
    for k in [0:s] do
      out := out.push acc
      acc := acc + a i k
  return out

def fill (n s : Nat) (a : Nat → Nat → Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty (n * s)
  for i in [0:n] do
    for k in [0:s] do
      out := out.push (a i k)
  return out

/-- `dens i k` for all shifted cells, `ldens I k` for the lines -/
def mkTab (K sc s : Nat) (dens ldens : Nat → Nat → Nat) : Tab :=
  let g := fill s s dens
  let z := prefixes s (fun i k => at' g s i k)
  let f := prefixes s (fun i k => (2 * k + 1) * at' g s i k)
  let m := prefixes s (fun i k => at' z s k i)
  let zp := prefixes s (fun i k => at' g s i k - at' g s (i - 1) k)
  let zn := prefixes s (fun i k => at' g s (i - 1) k - at' g s i k)
  let c3 := fill s s (fun i k => (List.range 3).foldl (fun a u => (List.range 3).foldl (fun a v => max a (at' g s (i + u - 1) (k + v - 1))) a) 0)
  let ld := fill (K + 1) s ldens
  let lz := Id.run do
    let mut out : Array Nat := Array.mkEmpty ((K + 1) * s)
    for i in [0:K + 1] do
      let mut acc := 0
      for k in [0:s] do
        out := out.push acc
        acc := acc + at' ld s i k
    return out
  { K, sc, s, g, z, f, m, zp, zn, c3, ld, lz }

/-- certificate for one side `K`: the lower left quarter of the area densities, then the lines `1, …, K/2` on half of the side -/
def finiteTab (K sc : Nat) (a : Array Nat) : Tab :=
  let n := 12 * K
  let m := n / 2
  let fold (i : Nat) := if i < m then i else n - 1 - i
  let cl (i : Nat) := min (i - OFF) (n - 1)   -- shifted cell to cell, clamped
  let out (i : Nat) := decide (i < OFF ∨ n + OFF ≤ i)
  mkTab K sc (n + 2 * OFF)
    (fun i k => let v := a.getD (fold (cl i) * m + fold (cl k)) 0; if out i || out k then max v (2 * sc) else v)
    (fun I k => if I = 0 ∨ K ≤ I then 0 else if out k then 12 * sc else 12 * a.getD (m * m + ((if I ≤ K / 2 then I else K - I) - 1) * m + fold (cl k)) 0)

/-- the table of a certificate file `FINITE K 12 sc …` -/
def ofFinite (s : String) : Tab :=
  let d := digits s
  finiteTab (d.getD 0 0) (d.getD 2 0) (d.extract 3 d.size)

end SqCover
