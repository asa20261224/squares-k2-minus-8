import SqCheck.Checker
/-! For the containers of side at least 26 the pattern of the densities is periodic along the walls. There some positions of a unit square have measure
exactly 1. The boxes around them are left to a separate argument, see `Strip`. -/
namespace SqCover

/-- the pattern is periodic from here on, minus one cell -/
abbrev cP : Nat := (143 + OFF) * U
/-- the search covers the squares with leftmost corner before `xP` and lowest corner before `cP` -/
abbrev xP : Nat := (156 + OFF) * U
/-- the largest slope (about 1/1100) and the size of the regions without slack -/
abbrev tP : Nat := 15252
abbrev lP : Nat := U / 2

/-- Every square of the chart in the box lies outside the domain of the search, or it is almost upright, it belongs to the periodic part,
and its lowest corner has distance at most `lP` from a line `y = 12 j`; if it lies below that line, the bottom edge crosses the line soon. -/
def skipP (C : Chart) (B : Box) (G : Geo) : Bool :=
  let r := dX C B 0 0 G.x2 G.y2 + dY C B 0 0 G.x2 G.y2
  let e := B.t1 * V * nu B.t1 / (V * V + B.t1 * B.t1) + 1
  cP + r ≤ G.y2 || xP + r + e ≤ G.x2 ||
  (B.t1 ≤ tP && cP + r + e ≤ G.x2 && (if C.ty then B.b1 + r ≤ G.x2 + lP else G.y2 + r + 12 * U ≤ ci C.J' * U + lP))

/-- Another rule for the choice of the split. It separates the errors of the left and right edges from those of the bottom and top edges. It is much
better for the charts with a full chord on the line `x = 156`, and worse for the others. -/
def weightsP (T : Tab) (C : Chart) (B : Box) (G : Geo) (c : Option Coef) : Nat × Nat × Nat :=
  if C.tx || C.J != 13 then weights T C B G c else
  let da := B.a1 - B.a0
  let db := B.b1 - B.b0
  let dt := B.t1 - B.t0
  let w : Nat × Nat × Nat := match c with
    | none => ((if C.tx then G.tm + V / 50 else V) * da, (if C.ty then G.tm + V / 50 else V) * db, dt * (12 * U))
    | some c =>
      let sA := (if C.tx then G.tm + tiny else V) * da
      let sB := (if C.ty then G.tm + tiny else V) * db
      let sT := dt * (6 * U)
      let h := 144 * T.sc * U * V / 6000
      let a (q t : Nat) := f1 C c q t
      let b (q t : Nat) := f2 C c q t
      let vt := 2 * (f0 c B.t1 G.l1 G.m1 - f0 c B.t0 G.l0 G.m0) + (a B.a1 B.t1 + a B.a0 B.t1 - a B.a1 B.t0 - a B.a0 B.t0)
        + (b B.b1 B.t1 + b B.b0 B.t1 - b B.b1 B.t0 - b B.b0 B.t0)
      let ev := min c.ev c.err
      let eh := c.err - ev
      ((a B.a1 B.t1 - a B.a0 B.t1).natAbs / 2 + 2 * (ev * sA / (sA + sT + 1)) + h * da,
       (b B.b1 B.t1 - b B.b0 B.t1).natAbs / 2 + 2 * (eh * sB / (sB + sT + 1)) + h * db,
       vt.natAbs / 4 + 2 * (ev * sT / (sA + sT + 1) + eh * sT / (sB + sT + 1)) + h * (dt / 4))
  -- an interval of length 1 cannot be split
  (if da ≤ 1 then 0 else w.1 + 1, if db ≤ 1 then 0 else w.2.1 + 1, if dt ≤ 1 then 0 else w.2.2 + 1)
where
  tiny : Nat := V / 2000

def ruleP : Rule := ⟨skipP, weightsP⟩
end SqCover
