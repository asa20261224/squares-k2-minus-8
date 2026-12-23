import SqCover.Period
import SqCover.Cover
import SqCover.Bound
/-! The area of a tilted square contains full periods in its middle rows, and two triangles. -/
namespace SqCover
open MeasureTheory Set

variable {x2 y2 τ d : ℝ}

/-- the square with lowest corner `(x2,y2)` -/
theorem mem_tilt {x y : ℝ} : (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) ↔
    (x2 - τ * (y - y2) ≤ x ∧ x ≤ x2 - τ * (y - y2) + ell τ) ∧ (y2 + τ * (x - x2) ≤ y ∧ y ≤ y2 + τ * (x - x2) + ell τ) := by
  unfold sq; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- the middle rows -/
theorem mem_row (D : Dir τ d) {x y : ℝ} (h1 : y2 + τ * d ≤ y) (h2 : y ≤ y2 + d) (h3 : x2 - τ * (y - y2) ≤ x) (h4 : x ≤ x2 - τ * (y - y2) + ell τ) :
    (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) := by
  rw [mem_tilt]
  have t0 := D.t0; have hd := D.hd
  have hp : 0 < 1 + τ ^ 2 := by positivity
  refine ⟨⟨h3, h4⟩, ?_, ?_⟩
  · rw [hd] at h4; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h4), mul_nonneg hp.le (sub_nonneg.2 h1)]
  · rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h3), mul_nonneg hp.le (sub_nonneg.2 h2)]

/-- the triangle above the bottom edge -/
theorem mem_bot (D : Dir τ d) {x y : ℝ} (h1 : x2 ≤ x) (h2 : x ≤ x2 + d) (h3 : y2 + τ * (x - x2) ≤ y) (h4 : y ≤ y2 + τ * d) :
    (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) := by
  rw [mem_tilt]
  have t0 := D.t0; have hd := D.hd; have ed := D.ed; have e0 := D.e0
  have hy : y2 ≤ y := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1)]
  rw [hd]
  refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 hy)], by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h4)]⟩, h3, ?_⟩
  nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1), mul_nonneg t0.le e0.le]

/-- the triangle below the top edge -/
theorem mem_top (D : Dir τ d) {x y : ℝ} (h1 : x2 - τ * d ≤ x) (h2 : x ≤ x2 - τ * d + d) (h3 : y2 + d ≤ y) (h4 : y ≤ y2 + τ * (x - x2) + ell τ) :
    (x, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ) := by
  rw [mem_tilt]
  have t0 := D.t0; have hd := D.hd; have ed := D.ed; have e0 := D.e0
  rw [hd] at h4 ⊢
  refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h3)], ?_⟩, ?_, h4⟩
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h4), mul_nonneg (sq_nonneg τ) (sub_nonneg.2 h2)]
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2), mul_nonneg t0.le e0.le]

theorem sg_of_le {a b : ℝ} (h : a ≤ b) (x : ℝ) : sg a b x = if a < x ∧ x ≤ b then 1 else 0 := by
  unfold sg
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' : b < x ∧ x ≤ a => by linarith [h'.1, h'.2])), sub_zero]

/-- rows and triangles -/
theorem strip_area (D : Dir τ d) {n : ℕ} {g : ℕ → ℕ → ℝ} (hg : ∀ i k, 0 ≤ g i k) :
    (∫ y in y2 + τ * d..y2 + d, ∫ x in x2 - τ * (y - y2)..x2 - τ * (y - y2) + 12 * 4194304, gd n g x y)
      + (∫ x in x2..x2 + d, ∫ y in y2 + τ * (x - x2)..y2 + τ * d, gd n g x y)
      + (∫ x in x2 - τ * d..x2 - τ * d + d, ∫ y in y2 + d..y2 + τ * (x - x2) + ell τ, gd n g x y)
      ≤ ∫ q in sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ), gd n g q.1 q.2 := by
  have t0 := D.t0; have hd := D.hd; have ed := D.ed; have e0 := D.e0
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨i1, e1⟩ := strip_v (n := n) (g := g) (u := fun y => x2 - τ * (y - y2)) (v := fun y => x2 - τ * (y - y2) + 12 * 4194304) (by fun_prop) (by fun_prop)
    (by linarith : y2 + τ * d ≤ y2 + d)
  obtain ⟨i2, e2⟩ := strip_h (n := n) (g := g) (u := fun x => y2 + τ * (x - x2)) (v := fun _ => y2 + τ * d) (by fun_prop) (by fun_prop) (by linarith : x2 ≤ x2 + d)
  obtain ⟨i3, e3⟩ := strip_h (n := n) (g := g) (u := fun _ => y2 + d) (v := fun x => y2 + τ * (x - x2) + ell τ) (by fun_prop) (by fun_prop)
    (by linarith : x2 - τ * d ≤ x2 - τ * d + d)
  suffices key : _ from by
    have key := integral_mono ((i1.add i2).add i3) ((integrable_gd n g).indicator (measurable_sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ))) key
    rwa [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_indicator (measurable_sq _ _ _ _), e1, e2, e3] at key
  rintro ⟨x, y⟩
  have g0 := gd_nonneg (n := n) hg x y
  have hl := ell_pos τ
  simp only [Pi.add_apply]
  rw [sg_of_le (by linarith : x2 - τ * (y - y2) ≤ x2 - τ * (y - y2) + 12 * 4194304)]
  -- the three sets
  by_cases p1 : (y2 + τ * d < y ∧ y ≤ y2 + d) ∧ x2 - τ * (y - y2) < x ∧ x ≤ x2 - τ * (y - y2) + 12 * 4194304
  · rw [indicator_of_mem (mem_row D p1.1.1.le p1.1.2 p1.2.1.le (by linarith [p1.2.2]))]
    have a2 : (if x2 < x ∧ x ≤ x2 + d then sg (y2 + τ * (x - x2)) (y2 + τ * d) y else 0) ≤ 0 := by
      split_ifs with h
      · rw [sg_of_le (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h.2)]), ite_eq_right_of_eq_false _ _ (eq_false (fun h' : _ ∧ y ≤ y2 + τ * d => by linarith [h'.2, p1.1.1]))]
      · exact le_rfl
    have a3 : (if x2 - τ * d < x ∧ x ≤ x2 - τ * d + d then sg (y2 + d) (y2 + τ * (x - x2) + ell τ) y else 0) ≤ 0 := by
      split_ifs with h
      · rw [sg_of_le (by rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h.1.le)]), ite_eq_right_of_eq_false _ _ (eq_false (fun h' : y2 + d < y ∧ _ => by linarith [h'.1, p1.1.2]))]
      · exact le_rfl
    simp only [p1.1, p1.2, and_self, ite_true, one_mul]
    nlinarith [mul_nonneg (neg_nonneg.2 a2) g0, mul_nonneg (neg_nonneg.2 a3) g0]
  · have a1 : (if y2 + τ * d < y ∧ y ≤ y2 + d then (if x2 - τ * (y - y2) < x ∧ x ≤ x2 - τ * (y - y2) + 12 * 4194304 then (1:ℝ) else 0) else 0) = 0 := by
      split_ifs with h h'
      · exact absurd ⟨h, h'⟩ p1
      · rfl
      · rfl
    rw [a1, zero_mul, zero_add]
    by_cases p2 : (x2 < x ∧ x ≤ x2 + d) ∧ y2 + τ * (x - x2) < y ∧ y ≤ y2 + τ * d
    · rw [indicator_of_mem (mem_bot D p2.1.1.le p2.1.2 p2.2.1.le p2.2.2)]
      have a3 : (if x2 - τ * d < x ∧ x ≤ x2 - τ * d + d then sg (y2 + d) (y2 + τ * (x - x2) + ell τ) y else 0) ≤ 0 := by
        split_ifs with h
        · rw [sg_of_le (by rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h.1.le)]), ite_eq_right_of_eq_false _ _ (eq_false (fun h' : y2 + d < y ∧ _ => by linarith [h'.1, p2.2.2]))]
        · exact le_rfl
      rw [sg_of_le (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 p2.1.2)])]
      simp only [p2.1, p2.2, and_self, ite_true, one_mul]
      nlinarith [mul_nonneg (neg_nonneg.2 a3) g0]
    · have a2 : (if x2 < x ∧ x ≤ x2 + d then sg (y2 + τ * (x - x2)) (y2 + τ * d) y else 0) = 0 := by
        split_ifs with h
        · rw [sg_of_le (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h.2)]), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => p2 ⟨h, h'⟩))]
        · rfl
      rw [a2, zero_mul, zero_add]
      by_cases p3 : (x2 - τ * d < x ∧ x ≤ x2 - τ * d + d) ∧ y2 + d < y ∧ y ≤ y2 + τ * (x - x2) + ell τ
      · rw [indicator_of_mem (mem_top D p3.1.1.le p3.1.2 p3.2.1.le p3.2.2), sg_of_le (by linarith [p3.2.1, p3.2.2])]
        simp only [p3.1, p3.2, and_self, ite_true, one_mul]; exact le_rfl
      · have a3 : (if x2 - τ * d < x ∧ x ≤ x2 - τ * d + d then sg (y2 + d) (y2 + τ * (x - x2) + ell τ) y else 0) = 0 := by
          split_ifs with h
          · rw [sg_of_le (by rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h.1.le)]), ite_eq_right_of_eq_false _ _ (eq_false (fun h' => p3 ⟨h, h'⟩))]
          · rfl
        rw [a3, zero_mul]
        exact indicator_nonneg (fun _ _ => g0) _
end SqCover
