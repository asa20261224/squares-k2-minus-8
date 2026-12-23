import SqCover.Chords
import Mathlib.Algebra.Order.Floor.Semiring
/-! Every square with slope in `(0,1]` whose centre lies in the lower left quarter has a chart. -/
namespace SqCover
open Real

theorem natsub_le {a b : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h : (a:ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rw [natdiff]; exact max_le h0 h

theorem exists_cell {x : ℝ} (h : 24 * 4194304 ≤ x) : ∃ J : ℕ, (12 * (J:ℝ) + 24) * 4194304 ≤ x ∧ x < (12 * (J:ℝ) + 24) * 4194304 + 12 * 4194304 := by
  refine ⟨⌊(x - 24 * 4194304) / (12 * 4194304)⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (a := (x - 24 * 4194304) / (12 * 4194304)) (div_nonneg (by linarith) (by norm_num))
    rw [le_div_iff₀ (by norm_num)] at this; linarith
  · have := Nat.lt_floor_add_one ((x - 24 * 4194304) / (12 * 4194304))
    rw [div_lt_iff₀ (by norm_num)] at this; linarith

/-- what is needed about the numbers `d = 12 cos θ` and `τ d = 12 sin θ` -/
structure Dir (τ d : ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ 1
  hd : ell τ = d * (1 + τ ^ 2)
  d12 : d ≤ 12 * 4194304
  e0 : 0 < τ * d
  e1 : τ * d ≤ 85 / 10 * 4194304
  ed : τ * d ≤ d
  hu : τ * ust τ = d * (1 + τ ^ 2) - 12 * 4194304
  u0 : 0 ≤ ust τ

theorem Dir.mk' {τ d : ℝ} (ht0 : 0 < τ) (ht1 : τ ≤ 1) (hd : ell τ = d * (1 + τ ^ 2)) : Dir τ d := by
  have hl := ell_pos τ
  have hu := ell_eq τ
  have hu0 := ust_nonneg ht0.le
  have hsq := ell_sq τ
  have hp : 0 < 1 + τ ^ 2 := by positivity
  have hd0 : 0 < d := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (by linarith : 0 ≤ -d) hp.le]
  have hd2 : d ^ 2 * (1 + τ ^ 2) = (12 * 4194304) ^ 2 := by
    rw [hd] at hsq
    have : (1 + τ ^ 2) * (d ^ 2 * (1 + τ ^ 2)) = (1 + τ ^ 2) * (12 * 4194304) ^ 2 := by linear_combination hsq
    exact mul_left_cancel₀ hp.ne' this
  have hd12 : d ≤ 12 * 4194304 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg τ)]
  have he0 : 0 < τ * d := by positivity
  have he : τ * d ≤ 85 / 10 * 4194304 := by
    by_contra h; push Not at h
    have h1 : τ ^ 2 ≤ 1 := by nlinarith
    have h2 : (τ * d) ^ 2 * 2 ≤ (12 * 4194304) ^ 2 := by
      rw [← hd2]; nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 h1)]
    nlinarith
  exact ⟨ht0, ht1, hd, hd12, he0, he, by nlinarith, by linarith, hu0⟩

variable {x2 y2 τ d : ℝ}

theorem X_true (D : Dir τ d) {X a : ℝ} (ha : X + τ * a = x2 + τ * y2) (h0 : X ≤ x2) (h1 : x2 + d - τ * d ≤ X + 12 * 4194304) :
    (y2 - τ * x2) + τ * X ≤ a ∧ a + ust τ ≤ (y2 - τ * x2) + τ * (X + 12 * 4194304) + ell τ ∧
    (X ≤ x2 - τ * d → (y2 - τ * x2) + τ * X + ell τ ≤ a) ∧ y2 ≤ a ∧ a ≤ y2 + d + τ * d + 12 * 4194304 := by
  obtain ⟨t0, t1, hd, d12, e0, e1, ed, hu, u0⟩ := D
  have hp : 0 ≤ 1 + τ ^ 2 := by positivity
  rw [hd]
  have k2 : a + ust τ ≤ (y2 - τ * x2) + τ * (X + 12 * 4194304) + d * (1 + τ ^ 2) := by
    apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]
  refine ⟨?_, k2, fun h => ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h0)]
  · apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h)]
  · apply le_of_mul_le_mul_left _ t0
    nlinarith
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 t1) e0.le]

theorem X_false (D : Dir τ d) {X : ℝ} (h0 : x2 ≤ X) (h1 : X ≤ x2 + d - τ * d) :
    (x2 + τ * y2) - τ * ((y2 - τ * x2) + τ * X) ≤ X ∧ X ≤ (x2 + τ * y2) + ell τ - τ * ((y2 - τ * x2) + τ * X + ell τ) := by
  obtain ⟨t0, t1, hd, d12, e0, e1, ed, hu, u0⟩ := D
  have hp : 0 ≤ 1 + τ ^ 2 := by positivity
  rw [hd]
  exact ⟨by nlinarith [mul_nonneg hp (sub_nonneg.2 h0)], by nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]⟩

theorem Y_true (D : Dir τ d) {Y b : ℝ} (hb : Y - τ * b = y2 - τ * x2) (h0 : Y ≤ y2 + τ * d) (h1 : y2 + d ≤ Y + 12 * 4194304) :
    b ≤ (x2 + τ * y2) + ell τ - τ * Y ∧ (x2 + τ * y2) - τ * (Y + 12 * 4194304) ≤ b - ust τ ∧
    (Y ≤ y2 → b ≤ (x2 + τ * y2) - τ * Y) ∧ b ≤ x2 + d ∧ x2 - τ * d - 12 * 4194304 ≤ b := by
  obtain ⟨t0, t1, hd, d12, e0, e1, ed, hu, u0⟩ := D
  have hp : 0 ≤ 1 + τ ^ 2 := by positivity
  rw [hd]
  have k2 : (x2 + τ * y2) - τ * (Y + 12 * 4194304) ≤ b - ust τ := by
    apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]
  refine ⟨?_, k2, fun h => ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h0)]
  · apply le_of_mul_le_mul_left _ t0
    nlinarith [mul_nonneg hp (sub_nonneg.2 h)]
  · apply le_of_mul_le_mul_left _ t0
    nlinarith
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 t1) e0.le]

theorem Y_false (D : Dir τ d) {Y : ℝ} (h0 : y2 + τ * d ≤ Y) (h1 : Y ≤ y2 + d) :
    (y2 - τ * x2) + τ * ((x2 + τ * y2) + ell τ - τ * Y) ≤ Y ∧ Y ≤ (y2 - τ * x2) + ell τ + τ * ((x2 + τ * y2) - τ * Y) := by
  obtain ⟨t0, t1, hd, d12, e0, e1, ed, hu, u0⟩ := D
  have hp : 0 ≤ 1 + τ ^ 2 := by positivity
  rw [hd]
  exact ⟨by nlinarith [mul_nonneg hp (sub_nonneg.2 h0)], by nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]⟩

theorem valid_of (D : Dir τ d) {C : Chart} {p : Pos} (hs : p.s = τ) (hα : C.α p = x2 + τ * y2) (hβ : C.β p = y2 - τ * x2)
    (hX : 24 * 4194304 ≤ x2 - τ * d) (hY : 24 * 4194304 ≤ y2)
    (hx : C.tx = true → C.X ≤ x2 ∧ x2 + d - τ * d ≤ C.X + 12 * 4194304) (hx' : C.tx = false → x2 ≤ C.X ∧ C.X ≤ x2 + d - τ * d)
    (hy : C.ty = true → C.Y ≤ y2 + τ * d ∧ y2 + d ≤ C.Y + 12 * 4194304) (hy' : C.ty = false → y2 + τ * d ≤ C.Y ∧ C.Y ≤ y2 + d) :
    C.Valid p ∧ (startBox C).Has p := by
  have t0 := D.t0; have t1 := D.t1
  have hpt : p.t = 16777216 * τ := by rw [← hs]; unfold Pos.s; ring
  have X0 : C.J = 0 → C.X = 24 * 4194304 := by intro h; unfold Chart.X ci; rw [h]; push_cast; ring
  have Y0 : C.J' = 0 → C.Y = 24 * 4194304 := by intro h; unfold Chart.Y ci; rw [h]; push_cast; ring
  have ax : C.tx = true → C.X + τ * p.a = x2 + τ * y2 := by intro h; rw [← hα]; unfold Chart.α; rw [hs]; simp [h]
  have ax' : C.tx = false → p.a + τ * C.y₀ = x2 + τ * y2 := by intro h; rw [← hα]; unfold Chart.α; rw [hs]; simp [h]
  have ay : C.ty = true → C.Y - τ * p.b = y2 - τ * x2 := by intro h; rw [← hβ]; unfold Chart.β; rw [hs]; simp [h]
  have ay' : C.ty = false → p.b - τ * C.x₀ = y2 - τ * x2 := by intro h; rw [← hβ]; unfold Chart.β; rw [hs]; simp [h]
  have xx : (C.x₀ : ℝ) = if C.tx then C.X + 6 * 4194304 else C.X := by unfold Chart.x₀ Chart.X; split_ifs <;> push_cast <;> ring
  have yy : (C.y₀ : ℝ) = if C.ty then C.Y + 6 * 4194304 else C.Y := by unfold Chart.y₀ Chart.Y; split_ifs <;> push_cast <;> ring
  have d12 := D.d12; have e0 := D.e0; have e1 := D.e1; have ed := D.ed
  have x1 : x2 - 6 * 4194304 ≤ C.x₀ ∧ (C.x₀ : ℝ) ≤ x2 + d + 6 * 4194304 ∧ (C.x₀ : ℝ) - 145 / 10 * 4194304 ≤ x2 - τ * d ∧ x2 + d ≤ C.x₀ + 145 / 10 * 4194304 := by
    rw [xx]; rcases h : C.tx with _ | _
    · obtain ⟨h1, h2⟩ := hx' h; simp only [Bool.false_eq_true, ite_false]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := hx h; simp only [ite_true]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have y1 : y2 - 6 * 4194304 ≤ C.y₀ ∧ (C.y₀ : ℝ) ≤ y2 + d + 6 * 4194304 ∧ (C.y₀ : ℝ) - 145 / 10 * 4194304 ≤ y2 ∧ y2 + d + τ * d ≤ C.y₀ + 145 / 10 * 4194304 := by
    rw [yy]; rcases h : C.ty with _ | _
    · obtain ⟨h1, h2⟩ := hy' h; simp only [Bool.false_eq_true, ite_false]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := hy h; simp only [ite_true]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨x11, x12, x13, x14⟩ := x1
  obtain ⟨y11, y12, y13, y14⟩ := y1
  constructor
  · refine ⟨by rw [hpt]; positivity, by rw [hpt]; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hs]
    · intro h hJ; rw [hβ]; exact (X_true D (ax h) (hx h).1 (hx h).2).2.2.1 (by rw [X0 hJ]; exact hX)
    · intro h; rw [hβ]; exact (X_true D (ax h) (hx h).1 (hx h).2).1
    · intro h; rw [hβ]; exact (X_true D (ax h) (hx h).1 (hx h).2).2.1
    · intro h; rw [hα, hβ]; exact (X_false D (hx' h).1 (hx' h).2).1
    · intro h; rw [hα, hβ]; exact (X_false D (hx' h).1 (hx' h).2).2
    · intro h hJ; rw [hα]; exact (Y_true D (ay h) (hy h).1 (hy h).2).2.2.1 (by rw [Y0 hJ]; exact hY)
    · intro h; rw [hα]; exact (Y_true D (ay h) (hy h).1 (hy h).2).1
    · intro h; rw [hα]; exact (Y_true D (ay h) (hy h).1 (hy h).2).2.1
    · intro h; rw [hα, hβ]; exact (Y_false D (hy' h).1 (hy' h).2).1
    · intro h; rw [hα, hβ]; exact (Y_false D (hy' h).1 (hy' h).2).2
  · have eX : ((ci C.J * U : ℕ) : ℝ) = C.X := rfl
    have eY : ((ci C.J' * U : ℕ) : ℝ) = C.Y := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [startBox]
    · rcases h : C.tx with _ | _ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> apply natsub_le <;> push_cast at eX ⊢
      · have := ax' h; have := hx' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 y12)]
      · rw [eX]; have := ax' h; have := hx' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 y12)]
      · have := X_true D (ax h) (hx h).1 (hx h).2; linarith
      · have := X_true D (ax h) (hx h).1 (hx h).2; linarith
    · rcases h : C.tx with _ | _ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> push_cast at eX ⊢
      · rw [eX]; have := ax' h; have := hx' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 y11)]
      · have := X_true D (ax h) (hx h).1 (hx h).2; linarith
    · rcases h : C.ty with _ | _ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> apply natsub_le <;> push_cast at eY ⊢
      · have := ay' h; have := hy' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 x11)]
      · rw [eY]; have := ay' h; have := hy' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 x11)]
      · have := Y_true D (ay h) (hy h).1 (hy h).2; linarith
      · have := Y_true D (ay h) (hy h).1 (hy h).2; linarith
    · rcases h : C.ty with _ | _ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> push_cast at eY ⊢
      · rw [eY]; have := ay' h; have := hy' h; nlinarith [mul_nonneg t0.le (sub_nonneg.2 x12)]
      · have := Y_true D (ay h) (hy h).1 (hy h).2; linarith
    · rw [hpt]; push_cast; positivity
    · rw [hpt]; push_cast; linarith

/-- `(x2,y2)` is the lowest corner of the square, `d = 12 cos θ`; the lines of the chart lie before the highest corner and before the leftmost corner -/
theorem exists_chart (A B : ℕ) (D : Dir τ d) (hX : 24 * 4194304 ≤ x2 - τ * d) (hY : 24 * 4194304 ≤ y2)
    (hcx : x2 + d - τ * d < (12 * A + 24) * 4194304) (hcy : y2 + d < (12 * B + 24) * 4194304) :
    ∃ (C : Chart) (p : Pos), C.J < A ∧ C.J' < B ∧ (C.tx = false → 1 ≤ C.J) ∧ (C.ty = false → 1 ≤ C.J') ∧ C.Valid p ∧
      (startBox C).Has p ∧ C.α p = x2 + τ * y2 ∧ C.β p = y2 - τ * x2 ∧ p.s = τ := by
  have d12 := D.d12; have e0 := D.e0; have e1 := D.e1; have ed := D.ed; have t0 := D.t0
  obtain ⟨J, j0, j1⟩ := exists_cell (x := x2) (by linarith)
  obtain ⟨J', i0, i1⟩ := exists_cell (x := y2 + τ * d) (by linarith)
  have FX : ∃ (tx : Bool) (J : ℕ), J < A ∧ (tx = false → 1 ≤ J) ∧ (tx = true → (12 * (J:ℝ) + 24) * 4194304 ≤ x2 ∧ x2 + d - τ * d ≤ (12 * (J:ℝ) + 24) * 4194304 + 12 * 4194304)
      ∧ (tx = false → x2 ≤ (12 * (J:ℝ) + 24) * 4194304 ∧ (12 * (J:ℝ) + 24) * 4194304 ≤ x2 + d - τ * d) := by
    rcases le_total (x2 + d - τ * d) ((12 * (J:ℝ) + 24) * 4194304 + 12 * 4194304) with h | h
    · refine ⟨true, J, ?_, by simp, fun _ => ⟨j0, h⟩, by simp⟩
      have : (J : ℝ) < A := by linarith
      exact_mod_cast this
    · refine ⟨false, J + 1, ?_, by simp, by simp, fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      have : ((J + 1 : ℕ) : ℝ) < A := by push_cast; linarith
      exact_mod_cast this
  have FY : ∃ (ty : Bool) (J : ℕ), J < B ∧ (ty = false → 1 ≤ J) ∧ (ty = true → (12 * (J:ℝ) + 24) * 4194304 ≤ y2 + τ * d ∧ y2 + d ≤ (12 * (J:ℝ) + 24) * 4194304 + 12 * 4194304)
      ∧ (ty = false → y2 + τ * d ≤ (12 * (J:ℝ) + 24) * 4194304 ∧ (12 * (J:ℝ) + 24) * 4194304 ≤ y2 + d) := by
    rcases le_total (y2 + d) ((12 * (J':ℝ) + 24) * 4194304 + 12 * 4194304) with h | h
    · refine ⟨true, J', ?_, by simp, fun _ => ⟨i0, h⟩, by simp⟩
      have : (J' : ℝ) < B := by linarith
      exact_mod_cast this
    · refine ⟨false, J' + 1, ?_, by simp, by simp, fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      have : ((J' + 1 : ℕ) : ℝ) < B := by push_cast; linarith
      exact_mod_cast this
  obtain ⟨tx, Jx, a1, a2, a3, a4⟩ := FX
  obtain ⟨ty, Jy, b1, b2, b3, b4⟩ := FY
  let C : Chart := ⟨tx, Jx, ty, Jy⟩
  let p : Pos := ⟨if tx then (x2 + τ * y2 - C.X) / τ else x2 + τ * y2 - τ * C.y₀, if ty then (C.Y - (y2 - τ * x2)) / τ else y2 - τ * x2 + τ * C.x₀, 16777216 * τ⟩
  have hs : p.s = τ := by unfold Pos.s; simp only [p]; ring
  have hα : C.α p = x2 + τ * y2 := by
    unfold Chart.α; rw [hs]; cases tx <;> simp only [C, p, Bool.false_eq_true, ite_true, ite_false]
    · ring
    · field_simp; ring
  have hβ : C.β p = y2 - τ * x2 := by
    unfold Chart.β; rw [hs]; cases ty <;> simp only [C, p, Bool.false_eq_true, ite_true, ite_false]
    · ring
    · field_simp; ring
  have eX : C.X = (12 * (Jx:ℝ) + 24) * 4194304 := by unfold Chart.X ci; push_cast; ring
  have eY : C.Y = (12 * (Jy:ℝ) + 24) * 4194304 := by unfold Chart.Y ci; push_cast; ring
  obtain ⟨v, w⟩ := valid_of D hs hα hβ hX hY (by rw [eX]; exact a3) (by rw [eX]; exact a4) (by rw [eY]; exact b3) (by rw [eY]; exact b4)
  exact ⟨C, p, a1, b1, a2, b2, v, w, hα, hβ, hs⟩
end SqCover
