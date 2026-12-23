import SqCover.Geo
/-! Squares in the coordinates of a chart, and boxes that contain no square of the chart. -/
namespace SqCover
open Real

/-- coordinates `q₁ = a`, `q₂ = b`, slope `t / V` -/
structure Pos where
  a : ℝ
  b : ℝ
  t : ℝ

/-- the slope -/
noncomputable def Pos.s (p : Pos) : ℝ := p.t / 16777216

/-- abscissa of the line `x = 12 J` -/
def Chart.X (C : Chart) : ℝ := (ci C.J * U : ℕ)
def Chart.Y (C : Chart) : ℝ := (ci C.J' * U : ℕ)

/-- the left edge lies on `x + s y = α` -/
noncomputable def Chart.α (C : Chart) (p : Pos) : ℝ := if C.tx then C.X + p.s * p.a else p.a + p.s * C.y₀
/-- the bottom edge lies on `y - s x = β` -/
noncomputable def Chart.β (C : Chart) (p : Pos) : ℝ := if C.ty then C.Y - p.s * p.b else p.b - p.s * C.x₀

/-- the conditions under which the lines of the chart have the chords that the bound assumes -/
structure Chart.Valid (C : Chart) (p : Pos) : Prop where
  t0 : 0 ≤ p.t
  t1 : p.t ≤ 16777216
  x0 : C.tx = true → C.J = 0 → C.β p + p.s * C.X + ell p.s ≤ p.a
  x1 : C.tx = true → C.β p + p.s * C.X ≤ p.a
  x2 : C.tx = true → p.a + ust p.s ≤ C.β p + p.s * (C.X + 12 * 4194304) + ell p.s
  x3 : C.tx = false → C.α p - p.s * (C.β p + p.s * C.X) ≤ C.X
  x4 : C.tx = false → C.X ≤ C.α p + ell p.s - p.s * (C.β p + p.s * C.X + ell p.s)
  y0 : C.ty = true → C.J' = 0 → p.b ≤ C.α p - p.s * C.Y
  y1 : C.ty = true → p.b ≤ C.α p + ell p.s - p.s * C.Y
  y2 : C.ty = true → C.α p - p.s * (C.Y + 12 * 4194304) ≤ p.b - ust p.s
  y3 : C.ty = false → C.β p + p.s * (C.α p + ell p.s - p.s * C.Y) ≤ C.Y
  y4 : C.ty = false → C.Y ≤ C.β p + ell p.s + p.s * (C.α p - p.s * C.Y)

structure Box.Has (B : Box) (p : Pos) : Prop where
  a0 : (B.a0 : ℝ) ≤ p.a
  a1 : p.a ≤ B.a1
  b0 : (B.b0 : ℝ) ≤ p.b
  b1 : p.b ≤ B.b1
  t0 : (B.t0 : ℝ) ≤ p.t
  t1 : p.t ≤ B.t1

/-- a function that is affine in each of two variables, on a rectangle -/
theorem corners_pos {c c1 c2 c3 x0 x1 y0 y1 x y : ℝ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h00 : 0 < c + c1 * x0 + c2 * y0 + c3 * (x0 * y0)) (h10 : 0 < c + c1 * x1 + c2 * y0 + c3 * (x1 * y0))
    (h01 : 0 < c + c1 * x0 + c2 * y1 + c3 * (x0 * y1)) (h11 : 0 < c + c1 * x1 + c2 * y1 + c3 * (x1 * y1)) :
    0 < c + c1 * x + c2 * y + c3 * (x * y) := by
  obtain ⟨r, r0, r1, rfl⟩ := exists_mix hx0 hx1
  obtain ⟨s, s0, s1, rfl⟩ := exists_mix hy0 hy1
  have k : ∀ {s x y : ℝ}, 0 ≤ s → s ≤ 1 → 0 < x → 0 < y → 0 < mix s x y := by
    intro s x y a b c d
    rcases eq_or_lt_of_le a with rfl | h
    · unfold mix; linarith
    · unfold mix; nlinarith [mul_pos h d, mul_nonneg (sub_nonneg.2 b) c.le]
  have := k s0 s1 (k r0 r1 h00 h10) (k r0 r1 h01 h11)
  convert this using 1
  unfold mix; ring

theorem ell_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : ell x ≤ ell y := by
  unfold ell
  have : √(1 + x ^ 2) ≤ √(1 + y ^ 2) := sqrt_le_sqrt (by nlinarith)
  linarith

theorem ell_le_nu_of_le {t : ℝ} {n : ℕ} (h0 : 0 ≤ t) (h : t ≤ n) : ell (t / 16777216) ≤ nu n :=
  (ell_mono (by positivity) (by gcongr)).trans (ell_le_nu n)
end SqCover
