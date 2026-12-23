/-!
# The covering checker

All numbers are integers. One cell has side 1/12 of a unit square; a unit square has side 12 cells.
Positions are multiples of `1/U` cell, shifted by `OFF` cells so that they are not negative; slopes are multiples of `1/V`.

A square with tilt `θ ∈ [0°,45°]`, `t = tan θ`, is `{α ≤ x + t y ≤ α + ℓ, β ≤ y - t x ≤ β + ℓ}` with `ℓ = 12 √(1+t²)`.
Its left, right, bottom and top edges lie on `x = α - t y`, `x = α + ℓ - t y`, `y = β + t x`, `y = β + ℓ + t x`.
A box is a product of three intervals in the coordinates `(q₁, q₂, t)` of a chart, see `Chart`.
-/
namespace SqCover

abbrev U : Nat := 4194304
abbrev V : Nat := 16777216
/-- padding (cells) in front of the container -/
abbrev OFF : Nat := 24

/-- Tables with `s` columns; entry `(i,k)` is at `i * s + k`. -/
structure Tab where
  K : Nat          -- side of the container (unit squares)
  sc : Nat         -- the number that stands for density 1
  s : Nat          -- cells per side of the tables
  g : Array Nat    -- density of cell (i,k), symmetric
  z : Array Nat    -- z(i,k)  = Σ_{l<k} g(i,l)
  f : Array Nat    -- f(i,k)  = Σ_{l<k} (2l+1) g(i,l)
  m : Array Nat    -- m(i,k)  = Σ_{l<k} z(l,i)
  zp : Array Nat   -- zp(i,k) = Σ_{l<k} (g(i,l) - g(i-1,l))⁺
  zn : Array Nat   -- zn(i,k) = Σ_{l<k} (g(i-1,l) - g(i,l))⁺
  c3 : Array Nat   -- largest g on the 3 x 3 cells around (i,k)
  ld : Array Nat   -- density of the line x = 12 I (or y = 12 I) in cell k, at (I,k)
  lz : Array Nat   -- lz(I,k) = Σ_{l<k} ld(I,l)
deriving Inhabited

@[inline] def at' (a : Array Nat) (s i k : Nat) : Nat := a.getD (i * s + k) 0

/-- piecewise linear function with values `p k` at the grid points and slope `a k` in cell `k`; unit `1/U` -/
@[inline] def lin (p a : Nat → Nat) (v : Nat) : Nat := p (v / U) * U + a (v / U) * (v % U)

/-- `∫₀^v g(i,·)`; unit `1/U` -/
@[inline] def zAt (T : Tab) (i v : Nat) : Nat := lin (at' T.z T.s i) (at' T.g T.s i) v
/-- mass of `[0,i] × [0,v]`; unit `1/U` -/
@[inline] def mAt (T : Tab) (i v : Nat) : Nat := lin (at' T.m T.s i) (fun k => at' T.z T.s k i) v
/-- `2 ∫₀^v v' g(i,v') dv'`; unit `1/U²` -/
@[inline] def fAt (T : Tab) (i v : Nat) : Nat :=
  at' T.f T.s i (v / U) * (U * U) + at' T.g T.s i (v / U) * (v * v - v / U * U * (v / U * U))
/-- `∫₀^v (g(i,·) - g(i-1,·))⁺` if `pos`, otherwise `∫₀^v (g(i-1,·) - g(i,·))⁺`; unit `1/U` -/
@[inline] def kAt (T : Tab) (pos : Bool) (i v : Nat) : Nat :=
  if pos then lin (at' T.zp T.s i) (fun k => at' T.g T.s i k - at' T.g T.s (i - 1) k) v
  else lin (at' T.zn T.s i) (fun k => at' T.g T.s (i - 1) k - at' T.g T.s i k) v
/-- mass of `[0,x] × [0,y]`; unit `1/U²` -/
@[inline] def m2 (T : Tab) (x y : Nat) : Nat := mAt T (x / U) y * U + zAt T (x / U) y * (x % U)

/-! ### One edge -/

/-- sums over the pieces of an edge -/
structure Acc where
  c : Nat  -- Σ mass left of the column
  x : Nat  -- Σ i * dz
  z : Nat  -- Σ dz
  f : Nat  -- Σ twice the first moments
  e : Nat  -- Σ kink errors
deriving Inhabited

@[inline] def clamp (lo hi x : Nat) : Nat := if x < lo then lo else if hi < x then hi else x

/-- `W` times the reference position at `vs + w`: it runs from `us` down to `us - S` (`dec`) or up to `us + S` -/
@[inline] def ur (dec : Bool) (us W S w : Nat) : Nat := if dec then us * W - S * w else us * W + S * w

/-- where the pieces of column `i` end, and where the error terms begin and end; no property of this choice is used -/
@[inline] def cuts (dec : Bool) (us W S D i w₁ : Nat) : Bool × Nat × Nat × Nat × Nat × Nat :=
  if dec then
    let last := decide (i * U + S ≤ us)
    let w₂ := if last then W else clamp w₁ W ((us - i * U) * W / S)
    let p := if us + D ≤ (i + 1) * U then w₁ else if S = 0 then w₂ else clamp w₁ w₂ (((us + D - (i + 1) * U) * W + S - 1) / S)
    let r := if S = 0 then (if i * U + D ≤ us then w₂ else w₁) else clamp w₁ w₂ ((us - (i * U + D)) * W / S)
    (last, w₂, w₁, p, r, w₂)
  else
    let last := decide (us + S ≤ (i + 1) * U)
    let w₂ := if last then W else clamp w₁ W (((i + 1) * U - us) * W / S)
    let p := if S = 0 then (if us + D ≤ (i + 1) * U then w₂ else w₁) else clamp w₁ w₂ (((i + 1) * U - (us + D)) * W / S)
    let r := if i * U + D ≤ us then w₁ else if S = 0 then w₂ else clamp w₁ w₂ (((i * U + D - us) * W + S - 1) / S)
    (last, w₂, p, w₂, w₁, r)

/-- on the piece `[a,b]` nothing reaches beyond the right (`right`) or left neighbour line of column `i` -/
@[inline] def clear (dec right : Bool) (us W S D i a b : Nat) : Bool :=
  a = b || (if right then ur dec us W S a + D * W ≤ (i + 1) * U * W && ur dec us W S b + D * W ≤ (i + 1) * U * W
    else (i * U + D) * W ≤ ur dec us W S a && (i * U + D) * W ≤ ur dec us W S b)

/-- the piece `[w₁,w₂]` belongs to column `i` up to one unit, and the kinks matter only on `[p₁,p₂]` and `[r₁,r₂]` -/
@[inline] def pieceOK (dec : Bool) (us W S D i w₁ w₂ p₁ p₂ r₁ r₂ : Nat) : Bool :=
  1 ≤ i && w₁ ≤ p₁ && p₁ ≤ p₂ && p₂ ≤ w₂ && w₁ ≤ r₁ && r₁ ≤ r₂ && r₂ ≤ w₂ && w₂ ≤ W
  && ur dec us W S w₁ ≤ ((i + 1) * U + 1) * W && ur dec us W S w₂ ≤ ((i + 1) * U + 1) * W
  && i * U * W ≤ ur dec us W S w₁ + W && i * U * W ≤ ur dec us W S w₂ + W
  && clear dec true us W S D i w₁ p₁ && clear dec true us W S D i p₂ w₂
  && clear dec false us W S D i w₁ r₁ && clear dec false us W S D i r₂ w₂

/-- Integrates along the edge from `vs + w₁` to `vs + W`; `D` bounds the distance of the true edges from the reference. -/
def edge (T : Tab) (dec pos : Bool) (vs us W S D : Nat) : Nat → Nat → Nat → Option Acc
  | 0, _, _ => none
  | n + 1, i, w₁ =>
    let (last, w₂, p₁, p₂, r₁, r₂) := cuts dec us W S D i w₁
    if pieceOK dec us W S D i w₁ w₂ p₁ p₂ r₁ r₂ then
      let c := mAt T i (vs + w₂) - mAt T i (vs + w₁)
      let z := zAt T i (vs + w₂) - zAt T i (vs + w₁)
      let f := fAt T i (vs + w₂) - fAt T i (vs + w₁)
      let e := (D + 1) * ((kAt T pos (i + 1) (vs + p₂) - kAt T pos (i + 1) (vs + p₁)) + (kAt T pos i (vs + r₂) - kAt T pos i (vs + r₁)))
      if w₂ = W then some ⟨c, i * z, z, f, e⟩
      else if last then none
      else match edge T dec pos vs us W S D n (if dec then i - 1 else i + 1) w₂ with
        | none => none
        | some a => some ⟨c + a.c, i * z + a.x, z + a.z, f + a.f, e + a.e⟩
    else none

/-! ### Charts and boxes -/

/-- `tx = false`: the line `x = 12 J` has a full chord in the square, and `q₁` is the abscissa of the left edge at the height `y₀`;
`tx = true`: `q₁` is the height at which the left edge crosses `x = 12 J`.
`ty = false`: the line `y = 12 J'` has a full chord, and `q₂` is the ordinate of the bottom edge at the abscissa `x₀`;
`ty = true`: `q₂` is the abscissa at which the bottom edge crosses `y = 12 J'`. -/
structure Chart where
  tx : Bool
  J : Nat
  ty : Bool
  J' : Nat
deriving Inhabited, Repr

/-- shifted cell index of the line `x = 12 I` -/
@[inline] def ci (I : Nat) : Nat := 12 * I + OFF
@[inline] def Chart.x₀ (C : Chart) : Nat := if C.tx then ci C.J * U + 6 * U else ci C.J * U
@[inline] def Chart.y₀ (C : Chart) : Nat := if C.ty then ci C.J' * U + 6 * U else ci C.J' * U

/-- `α U V = Pp` -/
@[inline] def Pp (C : Chart) (q t : Nat) : Nat := if C.tx then ci C.J * U * V + t * q else V * q + t * C.y₀
/-- `β U V = Qp - Qm` -/
@[inline] def Qp (C : Chart) (q : Nat) : Nat := if C.ty then ci C.J' * U * V else V * q
@[inline] def Qm (C : Chart) (q t : Nat) : Nat := if C.ty then t * q else t * C.x₀

structure Box where
  a0 : Nat
  a1 : Nat
  b0 : Nat
  b1 : Nat
  t0 : Nat
  t1 : Nat
deriving Inhabited, Repr

/-- `isq n ≥ √n` -/
@[inline] def isq (n : Nat) : Nat := Nat.sqrt n + 1
/-- lower bound of `12 √(1+t²)` on the tangent at `tm`; unit `1/U` -/
@[inline] def lam (t tm sm : Nat) : Nat := 12 * U * (V * V + t * tm) / (V * sm)
/-- upper bound of `12 √(1+t²)`; unit `1/U` -/
@[inline] def nu (t : Nat) : Nat := 12 * U * isq (V * V + t * t) / V + 1
/-- lower bound of `12 (√(1+t²) - 1)/t = 12 t / (1 + √(1+t²))`; unit `1/U` -/
@[inline] def mu (t : Nat) : Nat := 12 * U * t / (V + isq (V * V + t * t))

/-- the numbers of a box that do not depend on the position: `l0, l1` and `m0, m1` are the bounds `lam` and `mu` at both ends of the
slope interval, `(x2,y2)`, `e`, `te` describe the reference square -/
structure Geo where
  l0 : Nat
  l1 : Nat
  m0 : Nat
  m1 : Nat
  tm : Nat
  x2 : Nat
  y2 : Nat
  e : Nat
  te : Nat
deriving Inhabited

def geo (C : Chart) (B : Box) : Geo :=
  let tm := (B.t0 + B.t1) / 2
  let am := (B.a0 + B.a1) / 2
  let bm := (B.b0 + B.b1) / 2
  let sm := isq (V * V + tm * tm)
  let l0 := lam B.t0 tm sm
  let l1 := lam B.t1 tm sm
  let lm := (l0 + l1) / 2
  let D := V * V + tm * tm
  let pm := Pp C am tm
  let qp := Qp C bm
  let qm := Qm C bm tm
  { l0, l1, m0 := mu B.t0, m1 := mu B.t1, tm
    x2 := (pm * V + tm * qm - tm * qp) / D, y2 := (qp * V + tm * pm - qm * V) / D
    e := lm * (V * V) / D, te := lm * tm * V / D }

@[inline] def Geo.x1 (G : Geo) : Nat := G.x2 - G.te
@[inline] def Geo.x3 (G : Geo) : Nat := G.x2 + G.e
@[inline] def Geo.x4 (G : Geo) : Nat := G.x2 + G.e - G.te
@[inline] def Geo.y1 (G : Geo) : Nat := G.y2 + G.e
@[inline] def Geo.y3 (G : Geo) : Nat := G.y2 + G.te
@[inline] def Geo.y4 (G : Geo) : Nat := G.y2 + G.e + G.te

@[inline] def adist (a b : Nat) : Nat := (a - b) + (b - a)
/-- largest of four distances, divided by `V` and rounded up -/
@[inline] def dist4 (p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃ : Nat) : Nat :=
  max (max (adist p₀ r₀) (adist p₁ r₁)) (max (adist p₂ r₂) (adist p₃ r₃)) / V + 1

/-- distance of the left edge (`l = 0`) or right edge from the point `(x,y)`, in the direction of `x` -/
@[inline] def dX (C : Chart) (B : Box) (l0 l1 x y : Nat) : Nat :=
  dist4 (Pp C B.a0 B.t0 + V * l0) (V * x + B.t0 * y) (Pp C B.a1 B.t0 + V * l0) (V * x + B.t0 * y)
    (Pp C B.a0 B.t1 + V * l1) (V * x + B.t1 * y) (Pp C B.a1 B.t1 + V * l1) (V * x + B.t1 * y)
/-- distance of the bottom edge (`l = 0`) or top edge from the point `(x,y)`, in the direction of `y` -/
@[inline] def dY (C : Chart) (B : Box) (l0 l1 x y : Nat) : Nat :=
  dist4 (Qp C B.b0 + B.t0 * x + V * l0) (V * y + Qm C B.b0 B.t0) (Qp C B.b1 + B.t0 * x + V * l0) (V * y + Qm C B.b1 B.t0)
    (Qp C B.b0 + B.t1 * x + V * l1) (V * y + Qm C B.b0 B.t1) (Qp C B.b1 + B.t1 * x + V * l1) (V * y + Qm C B.b1 B.t1)

/-! ### The lower bound

It has the form `c0 + cA P + cB Q + cq q₁ + cr q₂ + ct t + cl V λ + cu V μ - err` with `P = α U V`, `Q = β U V`; the unit of mass is
`1/(2 U² V)`. Here `λ`, `μ` are the interpolations of `l0, l1` and `m0, m1`. -/
structure Coef where
  c0 : Int
  cA : Int
  cB : Int
  cq : Int
  cr : Int
  ct : Int
  cl : Int
  cu : Int
  err : Nat
  ev : Nat     -- the part of `err` that depends on `q₁`; used only for the choice of the split
deriving Inhabited

/-- the part that comes from the area density, minus the mass 144 of a unit square -/
def areaCoef (T : Tab) (C : Chart) (B : Box) (G : Geo) : Option Coef :=
  if G.x2 < G.te + 2 * U ∨ G.y2 < 2 * U ∨ T.s * U ≤ G.x3 + 4 * U ∨ T.s * U ≤ G.y4 + 4 * U ∨ G.e < G.te ∨ G.e = 0 then none else
  let dL1 := dX C B 0 0 G.x1 G.y1
  let dL2 := dX C B 0 0 G.x2 G.y2
  let dR3 := dX C B G.l0 G.l1 G.x3 G.y3
  let dR4 := dX C B G.l0 G.l1 G.x4 G.y4
  let dB2 := dY C B 0 0 G.x2 G.y2
  let dB3 := dY C B 0 0 G.x3 G.y3
  let dT1 := dY C B G.l0 G.l1 G.x1 G.y1
  let dT4 := dY C B G.l0 G.l1 G.x4 G.y4
  if U < dL2 + dB2 ∨ U < dL1 + dT1 ∨ U < dR3 + dB3 ∨ U < dR4 + dT4
     ∨ U < max dL1 dL2 + 1 ∨ U < max dR3 dR4 + 1 ∨ U < max dB2 dB3 + 1 ∨ U < max dT1 dT4 + 1
     ∨ G.x3 < G.x2 + dR3 ∨ G.x4 < G.x1 + dL1 ∨ G.y4 < G.y3 + dT4 ∨ G.y1 < G.y2 + dB2 then none else
  match edge T true true G.y2 G.x2 G.e G.te (max dL1 dL2) 40 ((G.x2 - 1) / U) 0,
        edge T true false G.y3 G.x3 G.e G.te (max dR3 dR4) 40 ((G.x3 - 1) / U) 0,
        edge T false true G.x2 G.y2 G.e G.te (max dB2 dB3) 40 (G.y2 / U) 0,
        edge T false false G.x1 G.y1 G.e G.te (max dT1 dT4) 40 (G.y1 / U) 0 with
  | some L, some R, some Bo, some To =>
    let cor := at' T.c3 T.s (G.x2 / U) (G.y2 / U) * (dB2 * (dL2 + dB2)) + at' T.c3 T.s (G.x1 / U) (G.y1 / U) * (dL1 * (dT1 + dL1))
      + at' T.c3 T.s (G.x3 / U) (G.y3 / U) * (dR3 * (dB3 + dR3)) + at' T.c3 T.s (G.x4 / U) (G.y4 / U) * (dT4 * (dR4 + dT4))
    some {
      c0 := 2 * V * ((m2 T G.x1 G.y1 : Int) + m2 T G.x3 G.y3 - m2 T G.x2 G.y2 - m2 T G.x4 G.y4)
        + 2 * U * V * ((R.c : Int) - R.x - L.c + L.x + To.c - To.x - Bo.c + Bo.x) - 144 * T.sc * U * (2 * U * V)
      cA := 2 * ((R.z : Int) - L.z), cB := 2 * ((To.z : Int) - Bo.z), cq := 0, cr := 0
      ct := (L.f : Int) - R.f - Bo.f + To.f, cl := 2 * ((R.z : Int) + To.z), cu := 0
      err := 2 * V * (L.e + R.e + Bo.e + To.e + cor)
      ev := 2 * V * (L.e + R.e + cor / 2) }
  | _, _, _, _ => none

/-- error (`1/U`) of the linear approximation of the cumulative mass of line `I` near `z0`, reach `R ≤ U` -/
@[inline] def lineErr (T : Tab) (upper : Bool) (I z0 R : Nat) : Nat :=
  let k := z0 / U
  let d := at' T.ld T.s I k
  let dn := at' T.ld T.s I (k - 1)
  let up := at' T.ld T.s I (k + 1)
  let ru := R - ((k + 1) * U - z0)
  let rd := R - (z0 - k * U)
  if upper then max (ru * (d - up)) (rd * (dn - d)) else max (ru * (up - d)) (rd * (d - dn))

/-- cumulative mass of line `I`; unit `1/U` -/
@[inline] def lAt (T : Tab) (I v : Nat) : Nat := lin (at' T.lz T.s I) (at' T.ld T.s I) v

/-- one end of a chord -/
inductive End where
  | edge (hi : Bool)    -- on the bottom/left (`false`) or top/right edge (`true`)
  | cross               -- at the crossing `q₁` or `q₂`
  | crossU              -- at the crossing shifted by `u`
deriving Inhabited, BEq, DecidableEq

/-- Position of an end on the vertical line `I`: centre value (`1/U`) and reach. -/
def vEnd (C : Chart) (B : Box) (G : Geo) (I : Nat) : End → Nat × Nat
  | .edge hi =>
    let X := ci I * U
    let bm := (B.b0 + B.b1) / 2
    let l0 := if hi then G.l0 else 0
    let l1 := if hi then G.l1 else 0
    let z := (Qp C bm + G.tm * X + V * ((l0 + l1) / 2) - Qm C bm G.tm) / V
    (z, dY C B l0 l1 X z)
  | .cross =>
    let z := (B.a0 + B.a1) / 2
    (z, max (adist B.a0 z) (adist B.a1 z))
  | .crossU =>
    let z := (B.a0 + B.a1) / 2 + (G.m0 + G.m1) / 2
    (z, max (max (adist (B.a0 + G.m0) z) (adist (B.a1 + G.m0) z)) (max (adist (B.a0 + G.m1) z) (adist (B.a1 + G.m1) z)))

/-- Position of an end on the horizontal line `I`. -/
def hEnd (C : Chart) (B : Box) (G : Geo) (I : Nat) : End → Nat × Nat
  | .edge hi =>
    let Y := ci I * U
    let am := (B.a0 + B.a1) / 2
    let l0 := if hi then G.l0 else 0
    let l1 := if hi then G.l1 else 0
    let z := (Pp C am G.tm + V * ((l0 + l1) / 2) - G.tm * Y) / V
    (z, dX C B l0 l1 z Y)
  | .cross =>
    let z := (B.b0 + B.b1) / 2
    (z, max (adist B.b0 z) (adist B.b1 z))
  | .crossU =>
    let z := (B.b0 + B.b1) / 2 - (G.m0 + G.m1) / 2
    (z, max (max (adist B.b0 (z + G.m0)) (adist B.b1 (z + G.m0))) (max (adist B.b0 (z + G.m1)) (adist B.b1 (z + G.m1))))

/-- adds `a` times the position of an end on the vertical line `I` -/
@[inline] def Coef.addV (c : Coef) (I : Nat) (a : Int) : End → Coef
  | .edge hi => { c with cB := c.cB + a, ct := c.ct + a * (ci I * U : Nat), cl := c.cl + if hi then a else 0 }
  | .cross => { c with cq := c.cq + a * V }
  | .crossU => { c with cq := c.cq + a * V, cu := c.cu + a }
/-- adds `a` times the position of an end on the horizontal line `I` -/
@[inline] def Coef.addH (c : Coef) (I : Nat) (a : Int) : End → Coef
  | .edge hi => { c with cA := c.cA + a, ct := c.ct - a * (ci I * U : Nat), cl := c.cl + if hi then a else 0 }
  | .cross => { c with cr := c.cr + a * V }
  | .crossU => { c with cr := c.cr + a * V, cu := c.cu - a }

/-- Adds the mass of the chord of line `I` between the ends `lo` and `hi`; `vert` for the lines `x = 12 I`. With `opt` the line is left
out where its chord is empty at the centre of the box. -/
def addLine (T : Tab) (C : Chart) (B : Box) (G : Geo) (vert opt : Bool) (I : Nat) (lo hi : End) (c : Coef) : Option Coef :=
  if I = 0 ∨ T.K ≤ I then some c else
  let (zh, Rh) := if vert then vEnd C B G I hi else hEnd C B G I hi
  let (zl, Rl) := if vert then vEnd C B G I lo else hEnd C B G I lo
  if opt ∧ zh ≤ zl then some c else
  if U < Rh ∨ U < Rl ∨ zh < U ∨ zl < U ∨ T.s * U ≤ zh + 3 * U ∨ T.s * U ≤ zl + 3 * U then none else
  let a : Int := 2 * U * at' T.ld T.s I (zh / U)
  let b : Int := 2 * U * at' T.ld T.s I (zl / U)
  let c := { c with
    c0 := c.c0 + 2 * U * V * ((lAt T I zh : Int) - lAt T I zl) - a * (V * zh : Nat) + b * (V * zl : Nat)
    err := c.err + 2 * U * V * (lineErr T true I zh Rh + lineErr T false I zl Rl)
    ev := if vert then c.ev else c.ev + 2 * U * V * (lineErr T true I zh Rh + lineErr T false I zl Rl) }
  some (if vert then (c.addV I a hi).addV I (-b) lo else (c.addH I a hi).addH I (-b) lo)

/-- the vertical lines of the chart -/
def linesV (T : Tab) (C : Chart) (B : Box) (G : Geo) (c : Coef) : Option Coef :=
  if C.tx then (addLine T C B G true true C.J .cross (.edge true) c).bind (addLine T C B G true true (C.J + 1) (.edge false) .crossU)
  else addLine T C B G true false C.J (.edge false) (.edge true) c
/-- the horizontal lines of the chart -/
def linesH (T : Tab) (C : Chart) (B : Box) (G : Geo) (c : Coef) : Option Coef :=
  if C.ty then (addLine T C B G false true C.J' (.edge false) .cross c).bind (addLine T C B G false true (C.J' + 1) .crossU (.edge true))
  else addLine T C B G false false C.J' (.edge false) (.edge true) c

/-- For squares next to the wall `x = 0` the left edge crosses `x = 0` above the top edge; this condition is used with a multiplier. -/
def wallX (C : Chart) (B : Box) (G : Geo) (c : Coef) : Coef :=
  if C.tx ∧ C.J = 0 ∧ V * B.a0 + max (max (Qm C B.b0 B.t0) (Qm C B.b1 B.t0)) (max (Qm C B.b0 B.t1) (Qm C B.b1 B.t1))
      < max (Qp C B.b0) (Qp C B.b1) + max (B.t0 * (OFF * U) + V * G.l0) (B.t1 * (OFF * U) + V * G.l1) then
    let k : Int := (((c.cA * G.tm + c.cq).toNat / (2 * U * V) : Nat) * (2 * U) : Nat)
    (c.addV 0 k (.edge true)).addV 0 (-k) .cross
  else c
def wallY (C : Chart) (B : Box) (G : Geo) (c : Coef) : Coef :=
  if C.ty ∧ C.J' = 0 ∧ min (Pp C B.a0 B.t0) (Pp C B.a0 B.t1) < V * B.b1 + B.t1 * (OFF * U) then
    let k : Int := (((c.cB * G.tm - c.cr).toNat / (2 * U * V) : Nat) * (2 * U) : Nat)
    (c.addH 0 k .cross).addH 0 (-k) (.edge false)
  else c

@[inline] def f1 (C : Chart) (c : Coef) (q t : Nat) : Int := c.cA * Pp C q t + c.cq * q
@[inline] def f2 (C : Chart) (c : Coef) (q t : Nat) : Int := c.cB * ((Qp C q : Int) - Qm C q t) + c.cr * q
@[inline] def f0 (c : Coef) (t l m : Nat) : Int := c.c0 + c.ct * t + c.cl * (V * l : Nat) + c.cu * (V * m : Nat)

/-- the bound is not negative at the eight corners of the box -/
def final (C : Chart) (B : Box) (G : Geo) (c : Coef) : Bool :=
  (c.err : Int) ≤ f0 c B.t0 G.l0 G.m0 + min (f1 C c B.a0 B.t0) (f1 C c B.a1 B.t0) + min (f2 C c B.b0 B.t0) (f2 C c B.b1 B.t0) &&
  (c.err : Int) ≤ f0 c B.t1 G.l1 G.m1 + min (f1 C c B.a0 B.t1) (f1 C c B.a1 B.t1) + min (f2 C c B.b0 B.t1) (f2 C c B.b1 B.t1)

/-- all coefficients of the bound -/
def coef (T : Tab) (C : Chart) (B : Box) (G : Geo) : Option Coef :=
  (((areaCoef T C B G).bind (linesV T C B G)).bind (linesH T C B G)).map fun c => wallY C B G (wallX C B G c)

/-- weights for the choice of the split: how much each coordinate contributes -/
def weights (T : Tab) (C : Chart) (B : Box) (G : Geo) : Option Coef → Nat × Nat × Nat
  | none => (sA, sB, sT)
  | some c =>
    let tot := sA + sB + sT + 1
    let h := 144 * T.sc * U * V / 600
    let a (q t : Nat) := f1 C c q t
    let b (q t : Nat) := f2 C c q t
    let dt := 2 * (f0 c B.t1 G.l1 G.m1 - f0 c B.t0 G.l0 G.m0) + (a B.a1 B.t1 + a B.a0 B.t1 - a B.a1 B.t0 - a B.a0 B.t0)
      + (b B.b1 B.t1 + b B.b0 B.t1 - b B.b1 B.t0 - b B.b0 B.t0)
    ((a B.a1 B.t1 - a B.a0 B.t1).natAbs / 2 + 2 * (c.err * sA / tot) + h * (B.a1 - B.a0),
     (b B.b1 B.t1 - b B.b0 B.t1).natAbs / 2 + 2 * (c.err * sB / tot) + h * (B.b1 - B.b0),
     dt.natAbs / 4 + 2 * (c.err * sT / tot) + h * ((B.t1 - B.t0) / 4))
where
  sA := (if C.tx then G.tm + V / 50 else V) * (B.a1 - B.a0)
  sB := (if C.ty then G.tm + V / 50 else V) * (B.b1 - B.b0)
  sT := (B.t1 - B.t0) * (12 * U)

/-! ### Boxes without a square of the chart -/

/-- the vertical lines: the conditions of the chart fail at every corner -/
def exclX (C : Chart) (B : Box) : Bool :=
  let X := ci C.J * U
  let Y := ci C.J' * U
  if C.tx then
    let e (q t l : Nat) := V * B.a1 + Qm C q t < Qp C q + t * X + (if C.J = 0 then V * l else 0)
    let f (q t : Nat) := Qp C q + t * (X + 12 * U) + V * nu t < V * B.a0 + V * mu t + Qm C q t
    let l0 := lam B.t0 B.t0 (isq (V * V + B.t0 * B.t0))
    let l1 := lam B.t1 B.t0 (isq (V * V + B.t0 * B.t0))
    (e B.b0 B.t0 l0 && e B.b1 B.t0 l0 && e B.b0 B.t1 l1 && e B.b1 B.t1 l1) ||
    (f B.b0 B.t0 && f B.b1 B.t0 && f B.b0 B.t1 && f B.b1 B.t1)
  else if C.ty then
    (V * V * X + B.t1 * B.t1 * (X - B.b0) < V * V * B.a0 + 6 * U * V * B.t0 + B.t0 * B.t0 * (B.b0 - X)) ||
    (V * V * B.a1 + 6 * U * V * B.t1 + B.t1 * B.t1 * (B.b1 - X) + V * nu B.t1 * (V - B.t0) < V * V * X + B.t0 * B.t0 * (X - B.b1))
  else
    (V * X + B.t0 * B.b1 < V * B.a0 + B.t0 * Y && V * X + B.t1 * B.b1 < V * B.a0 + B.t1 * Y) ||
    (V * B.a1 + B.t0 * Y + nu B.t1 * (V - B.t0) < V * X + B.t0 * B.b0 && V * B.a1 + B.t1 * Y + nu B.t1 * (V - B.t1) < V * X + B.t1 * B.b0)

/-- the horizontal lines -/
def exclY (C : Chart) (B : Box) : Bool :=
  let X := ci C.J * U
  let Y := ci C.J' * U
  if C.ty then
    let e (q t : Nat) := Pp C q t + (if C.J' = 0 then 0 else V * nu t) < V * B.b0 + t * Y
    let f (q t : Nat) := V * B.b1 + t * (Y + 12 * U) < Pp C q t + V * mu t
    (e B.a0 B.t0 && e B.a1 B.t0 && e B.a0 B.t1 && e B.a1 B.t1) || (f B.a0 B.t0 && f B.a1 B.t0 && f B.a0 B.t1 && f B.a1 B.t1)
  else if C.tx then
    (V * V * Y + B.t1 * B.t1 * (Y - B.a0) < V * V * B.b0 + V * B.t0 * (6 * U) + B.t0 * B.t0 * (B.a0 - Y)) ||
    (V * V * B.b1 + V * V * nu B.t1 + B.t1 * B.t1 * (B.a1 - Y) < V * V * Y + 6 * U * V * B.t0 + B.t0 * B.t0 * (Y - B.a1))
  else
    (V * Y + B.t0 * X < V * B.b0 + B.t0 * (B.a0 + 12 * U) && V * Y + B.t1 * X < V * B.b0 + B.t1 * (B.a0 + 12 * U)) ||
    (V * B.b1 + V * nu B.t0 + B.t0 * B.a1 < V * Y + B.t0 * X && V * B.b1 + V * nu B.t1 + B.t1 * B.a1 < V * Y + B.t1 * X)

/-! ### The search -/

@[inline] def accept (C : Chart) (B : Box) (G : Geo) : Option Coef → Bool
  | some c => final C B G c
  | none => false

/-- which coordinate to split: `2, 3, 4` for `q₁`, `q₂`, `t`; `5` if the box is too small -/
@[inline] def splitAt (B : Box) (w : Nat × Nat × Nat) : Nat :=
  if w.2.1 ≤ w.1 ∧ w.2.2 ≤ w.1 ∧ B.a0 + 2 ≤ B.a1 then 2
  else if w.2.2 ≤ w.2.1 ∧ B.b0 + 2 ≤ B.b1 then 3
  else if B.t0 + 2 ≤ B.t1 then 4
  else 5

/-- `skip`: boxes that are left to another argument; `weights`: rule for the choice of the split, no property of it is used -/
structure Rule where
  skip : Chart → Box → Geo → Bool
  weights : Tab → Chart → Box → Geo → Option Coef → Nat × Nat × Nat

/-- no box is left to another argument -/
def noSkip : Rule := ⟨fun _ _ _ => false, weights⟩

/-- `0`: the bound proves the box, `1`: the box contains no square of the chart, or it is left to another argument, otherwise `splitAt` -/
def step (T : Tab) (R : Rule) (C : Chart) (B : Box) : Nat :=
  let G := geo C B
  let c := coef T C B G
  if accept C B G c then 0
  else if exclX C B || exclY C B || R.skip C B G then 1
  else splitAt B (R.weights T C B G c)

/-- what the search does after one step -/
@[inline] def branch (S : Box → Bool) (B : Box) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => let m := (B.a0 + B.a1) / 2; S { B with a1 := m } && S { B with a0 := m }
  | 3 => let m := (B.b0 + B.b1) / 2; S { B with b1 := m } && S { B with b0 := m }
  | 4 => let m := (B.t0 + B.t1) / 2; S { B with t1 := m } && S { B with t0 := m }
  | _ => false

/-- a program that decides whether every square of the chart in the box has measure at least 1 or is left to another argument -/
def search (T : Tab) (R : Rule) (C : Chart) : Nat → Box → Bool
  | 0, _ => false
  | n + 1, B => branch (search T R C n) B (step T R C B)

/-- contains every square of the chart -/
def startBox (C : Chart) : Box :=
  { a0 := if C.tx then C.y₀ - 32 * U else ci C.J * U - 26 * U, a1 := if C.tx then C.y₀ + 32 * U else ci C.J * U + 6 * U
    b0 := if C.ty then C.x₀ - 32 * U else ci C.J' * U - 26 * U, b1 := if C.ty then C.x₀ + 32 * U else ci C.J' * U + 6 * U
    t0 := 0, t1 := V }

/-! ### Checks of the tables -/

/-- the tables belong together: recurrences of the partial sums, symmetry, local maxima -/
def tabOK (T : Tab) : Bool :=
  let s := T.s
  (List.range s).all fun i =>
    at' T.z s i 0 = 0 && at' T.f s i 0 = 0 && at' T.m s i 0 = 0 && at' T.zp s i 0 = 0 && at' T.zn s i 0 = 0 &&
    (List.range s).all fun k =>
      at' T.g s i k = at' T.g s k i && at' T.g s (s - 1 - i) k = at' T.g s i k &&
      ((List.range 3).all fun u => (List.range 3).all fun v => at' T.g s (i + u - 1) (k + v - 1) ≤ at' T.c3 s i k || s ≤ i + u - 1 || s ≤ k + v - 1) &&
      (s ≤ k + 1 ||
        (at' T.z s i (k + 1) = at' T.z s i k + at' T.g s i k && at' T.f s i (k + 1) = at' T.f s i k + (2 * k + 1) * at' T.g s i k &&
         at' T.m s i (k + 1) = at' T.m s i k + at' T.z s k i &&
         at' T.zp s i (k + 1) = at' T.zp s i k + (at' T.g s i k - at' T.g s (i - 1) k) &&
         at' T.zn s i (k + 1) = at' T.zn s i k + (at' T.g s (i - 1) k - at' T.g s i k)))

/-- the same for the lines -/
def linOK (T : Tab) : Bool :=
  let s := T.s
  s = 12 * T.K + 48 && ((List.range s).all fun k => at' T.ld s 0 k = 0) &&
  (List.range T.K).all fun I => at' T.lz s I 0 = 0 &&
    (List.range s).all fun k => (I = 0 || at' T.ld s (T.K - I) k = at' T.ld s I k) && at' T.ld s I (s - 1 - k) = at' T.ld s I k &&
      (s ≤ k + 1 || at' T.lz s I (k + 1) = at' T.lz s I k + at' T.ld s I k)

/-- the total mass of the container is less than that of `n` unit squares -/
def massOK (T : Tab) (n : Nat) : Bool :=
  let a := 24 * U
  let b := (12 * T.K + 24) * U
  m2 T b b + m2 T a a + 2 * U * ((List.range T.K).map fun I => lAt T I b).sum
    < n * (144 * T.sc * (U * U)) + m2 T b a + m2 T a b + 2 * U * ((List.range T.K).map fun I => lAt T I a).sum

/-- the searches for the four kinds of charts with given `J`, `J'` -/
def checkCell (T : Tab) (R : Rule) (n J J' : Nat) : Bool :=
  search T R ⟨true, J, true, J'⟩ n (startBox ⟨true, J, true, J'⟩) &&
  (J = 0 || search T R ⟨false, J, true, J'⟩ n (startBox ⟨false, J, true, J'⟩)) &&
  (J' = 0 || search T R ⟨true, J, false, J'⟩ n (startBox ⟨true, J, false, J'⟩)) &&
  (J = 0 || J' = 0 || search T R ⟨false, J, false, J'⟩ n (startBox ⟨false, J, false, J'⟩))

/-- the searches for all charts with given `J` -/
def checkRow (T : Tab) (R : Rule) (n J : Nat) : Bool := (List.range (T.K / 2 + 1)).all fun J' => checkCell T R n J J'

end SqCover
