import SqCover.Wall
/-! A tilted square has the area of the upright square; so its measure is at least 1 where the density is at least 1. -/
namespace SqCover
open MeasureTheory Set

theorem affine_integral (p q a b : ℝ) : ∫ y in a..b, (p + q * y) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous fun y : ℝ => q * y).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_linear, smul_eq_mul]; ring

theorem sg_le_ind {Q : Set (ℝ × ℝ)} {n : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ i k, 0 ≤ g i k) {u v x y : ℝ} (huv : u ≤ v) (h : u < x → x ≤ v → (x, y) ∈ Q) :
    sg u v x * gd n g x y ≤ Q.indicator (fun q : ℝ × ℝ => gd n g q.1 q.2) (x, y) := by
  have g0 := gd_nonneg (n := n) hg x y
  rw [sg_of_le huv]
  split_ifs with hc
  · rw [indicator_of_mem (h hc.1 hc.2), one_mul]
  · rw [zero_mul]; exact indicator_nonneg (fun _ _ => gd_nonneg hg _ _) _

/-- one horizontal slice -/
theorem slice {n : ℕ} {g : ℕ → ℕ → ℝ} {m p q p' q' a b : ℝ} (hab : a ≤ b)
    (huv : ∀ y, a < y → y ≤ b → p + q * y ≤ p' + q' * y) (hm : ∀ y, a < y → y ≤ b → ∀ x, p + q * y < x → x ≤ p' + q' * y → m ≤ gd n g x y) :
    m * ((p' - p) * (b - a) + (q' - q) * ((b ^ 2 - a ^ 2) / 2)) ≤ ∫ y in a..b, ∫ x in p + q * y..p' + q' * y, gd n g x y := by
  rw [← affine_integral, ← intervalIntegral.integral_const_mul]
  have i1 : IntervalIntegrable (fun y : ℝ => m * (p' - p + (q' - q) * y)) volume a b := (by fun_prop : Continuous fun y : ℝ => m * (p' - p + (q' - q) * y)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => ∫ x in p + q * y..p' + q' * y, gd n g x y) volume a b := by
    simp only [GG_sub]
    exact (ii_GG (by fun_prop) _ _).sub (ii_GG (by fun_prop) _ _)
  refine ii_le hab i1 i2 (fun y h1 h2 => ?_)
  have e : m * (p' - p + (q' - q) * y) = ∫ _ in p + q * y..p' + q' * y, m := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e]
  exact ii_le (huv y h1 h2) (continuous_const.intervalIntegrable _ _) (integrable_gd_left y).intervalIntegrable (fun x h3 h4 => hm y h1 h2 x h3 h4)

theorem centre_area {x2 y2 τ d : ℝ} (D : Dir τ d) {n : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ i k, 0 ≤ g i k) {m : ℝ}
    (hm : ∀ x y, x2 - τ * d < x → y2 < y → (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) → m ≤ gd n g x y) :
    m * (12 * 4194304) ^ 2 ≤ ∫ q in sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ), gd n g q.1 q.2 := by
  have t0 := D.t0; have t1 := D.t1; have hd := D.hd; have ed := D.ed; have e0 := D.e0; have d2 := D.d2
  have hd0 : 0 < d := by linarith
  have hp : 0 < 1 + τ ^ 2 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / τ := ⟨_, rfl⟩
  have ρτ : τ * ρ = 1 := by rw [hρ]; field_simp
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  -- membership in the three slices
  have mb : ∀ y, y2 < y → y ≤ y2 + τ * d → ∀ x, (x2 + τ * y2) + -τ * y < x → x ≤ (x2 - ρ * y2) + ρ * y → (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) := by
    intro y h1 h2 x h3 h4
    rw [mem_tilt]
    have k := mul_le_mul_of_nonneg_left h4 t0.le
    have k1 : τ * (x2 - ρ * y2 + ρ * y) = τ * x2 + (y - y2) := by linear_combination (y - y2) * ρτ
    rw [k1] at k
    have k2 : τ * (y - y2) ≤ τ * (τ * d) := mul_le_mul_of_nonneg_left (by linarith) t0.le
    have k3 : ρ * (y - y2) ≤ d := by
      have := mul_le_mul_of_nonneg_left (by linarith : y - y2 ≤ τ * d) ρ0.le
      linarith [show ρ * (τ * d) = d by linear_combination d * ρτ]
    refine ⟨⟨by linarith, by rw [hd]; linarith⟩, by linarith, ?_⟩
    rw [hd]
    nlinarith [mul_nonneg t0.le (by linarith : 0 ≤ x - (x2 - τ * (y - y2)))]
  have mm : ∀ y, y2 + τ * d < y → y ≤ y2 + d → ∀ x, (x2 + τ * y2) + -τ * y < x → x ≤ (x2 + τ * y2 + ell τ) + -τ * y → (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) :=
    fun y h1 h2 x h3 h4 => mem_row D h1.le h2 (by linarith) (by linarith)
  have mt : ∀ y, y2 + d < y → y ≤ y2 + d + τ * d → ∀ x, (x2 - τ * d - ρ * (y2 + d)) + ρ * y < x → x ≤ (x2 + τ * y2 + ell τ) + -τ * y → (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) := by
    intro y h1 h2 x h3 h4
    rw [mem_tilt]
    have k := mul_le_mul_of_nonneg_left h3.le t0.le
    have k1 : τ * (x2 - τ * d - ρ * (y2 + d) + ρ * y) = τ * (x2 - τ * d) + (y - (y2 + d)) := by linear_combination (y - (y2 + d)) * ρτ
    rw [k1] at k
    have k2 := mul_nonneg ρ0.le (by linarith : 0 ≤ y - (y2 + d))
    have k3 := mul_nonneg t0.le (by linarith : 0 ≤ y - (y2 + d))
    refine ⟨⟨by linarith, by linarith⟩, ?_, by rw [hd]; linarith⟩
    rw [hd] at h4
    nlinarith [mul_le_mul_of_nonneg_left h4 t0.le, mul_nonneg hp.le (by linarith : 0 ≤ y - (y2 + τ * d))]
  -- widths
  have wb : ∀ y, y2 < y → y ≤ y2 + τ * d → (x2 + τ * y2) + -τ * y ≤ (x2 - ρ * y2) + ρ * y := fun y h1 _ => by
    nlinarith [mul_pos t0 (sub_pos.2 h1), mul_pos ρ0 (sub_pos.2 h1)]
  have hl := ell_pos τ
  have wt : ∀ y, y2 + d < y → y ≤ y2 + d + τ * d → (x2 - τ * d - ρ * (y2 + d)) + ρ * y ≤ (x2 + τ * y2 + ell τ) + -τ * y := fun y h1 h2 => by
    have k3 : ρ * (y - (y2 + d)) ≤ d := by
      have := mul_le_mul_of_nonneg_left (by linarith : y - (y2 + d) ≤ τ * d) ρ0.le
      linarith [show ρ * (τ * d) = d by linear_combination d * ρτ]
    have k4 : τ * (y - (y2 + d)) ≤ τ * (τ * d) := mul_le_mul_of_nonneg_left (by linarith) t0.le
    rw [hd]; linarith
  obtain ⟨i1, e1⟩ := strip_v (n := n) (g := g) (u := fun y => (x2 + τ * y2) + -τ * y) (v := fun y => (x2 - ρ * y2) + ρ * y) (by fun_prop) (by fun_prop) (by linarith : y2 ≤ y2 + τ * d)
  obtain ⟨i2, e2⟩ := strip_v (n := n) (g := g) (u := fun y => (x2 + τ * y2) + -τ * y) (v := fun y => (x2 + τ * y2 + ell τ) + -τ * y) (by fun_prop) (by fun_prop) (by linarith : y2 + τ * d ≤ y2 + d)
  obtain ⟨i3, e3⟩ := strip_v (n := n) (g := g) (u := fun y => (x2 - τ * d - ρ * (y2 + d)) + ρ * y) (v := fun y => (x2 + τ * y2 + ell τ) + -τ * y) (by fun_prop) (by fun_prop)
    (by linarith : y2 + d ≤ y2 + d + τ * d)
  have key : (∫ y in y2..y2 + τ * d, ∫ x in (x2 + τ * y2) + -τ * y..(x2 - ρ * y2) + ρ * y, gd n g x y)
      + (∫ y in y2 + τ * d..y2 + d, ∫ x in (x2 + τ * y2) + -τ * y..(x2 + τ * y2 + ell τ) + -τ * y, gd n g x y)
      + (∫ y in y2 + d..y2 + d + τ * d, ∫ x in (x2 - τ * d - ρ * (y2 + d)) + ρ * y..(x2 + τ * y2 + ell τ) + -τ * y, gd n g x y)
      ≤ ∫ q in sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ), gd n g q.1 q.2 := by
    suffices key : _ from by
      have key := integral_mono ((i1.add i2).add i3) ((integrable_gd n g).indicator (measurable_sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ))) key
      rwa [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_indicator (measurable_sq _ _ _ _), e1, e2, e3] at key
    rintro ⟨x, y⟩
    simp only [Pi.add_apply]
    have ind0 : 0 ≤ (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)).indicator (fun q : ℝ × ℝ => gd n g q.1 q.2) (x, y) := indicator_nonneg (fun _ _ => gd_nonneg hg _ _) _
    by_cases p1 : y2 < y ∧ y ≤ y2 + τ * d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true p1), ite_eq_right_of_eq_false _ _ (eq_false (fun h : y2 + τ * d < y ∧ _ => by linarith [h.1, p1.2])),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h : y2 + d < y ∧ _ => by linarith [h.1, p1.2])), zero_mul, add_zero, add_zero]
      exact sg_le_ind hg (wb y p1.1 p1.2) (fun a b => mb y p1.1 p1.2 x a b)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false p1), zero_mul, zero_add]
      by_cases p2 : y2 + τ * d < y ∧ y ≤ y2 + d
      · rw [ite_eq_left_of_eq_true _ _ (eq_true p2), ite_eq_right_of_eq_false _ _ (eq_false (fun h : y2 + d < y ∧ _ => by linarith [h.1, p2.2])), zero_mul, add_zero]
        exact sg_le_ind hg (by linarith) (fun a b => mm y p2.1 p2.2 x a b)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false p2), zero_mul, zero_add]
        by_cases p3 : y2 + d < y ∧ y ≤ y2 + d + τ * d
        · rw [ite_eq_left_of_eq_true _ _ (eq_true p3)]
          exact sg_le_ind hg (wt y p3.1 p3.2) (fun a b => mt y p3.1 p3.2 x a b)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false p3), zero_mul]; exact ind0
  -- the three slices
  have s1 := slice (n := n) (g := g) (m := m) (by linarith : y2 ≤ y2 + τ * d) wb (fun y h1 h2 x h3 h4 => hm x y (by nlinarith [mul_le_mul_of_nonneg_left h2 t0.le, mul_nonneg t0.le (sub_nonneg.2 ed)]) h1 (mb y h1 h2 x h3 h4))
  have s2 := slice (n := n) (g := g) (m := m) (by linarith : y2 + τ * d ≤ y2 + d) (fun y _ _ => by linarith) (fun y h1 h2 x h3 h4 => hm x y (by nlinarith [mul_le_mul_of_nonneg_left h2 t0.le]) (by linarith) (mm y h1 h2 x h3 h4))
  have s3 := slice (n := n) (g := g) (m := m) (by linarith : y2 + d ≤ y2 + d + τ * d) wt (fun y h1 h2 x h3 h4 => hm x y (by nlinarith [mul_pos ρ0 (sub_pos.2 h1)]) (by linarith) (mt y h1 h2 x h3 h4))
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add s1 s2) s3).trans key)
  rw [← d2, hd]
  linear_combination (-(m * d ^ 2 * (1 + τ ^ 2)) * τ * 0) * ρτ + (-(m * τ * d ^ 2) / 2 + m * τ * d ^ 2 / 2) * ρτ
end SqCover
