import SqCover.Step
import SqCover.Pinwheel
import Mathlib.MeasureTheory.Integral.Prod
/-! The area density and the integral form of the pinwheel inequality. -/
namespace SqCover
open MeasureTheory Set

/-- density with value `g i k` on cell `(i,k)`, zero outside the table -/
noncomputable def gd (n : ℕ) (g : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := stp n (fun i => stp n (g i) y) x

variable {n : ℕ} {g : ℕ → ℕ → ℝ}

theorem gd_eq (x y : ℝ) : gd n g x y = if (0 < x ∧ x ≤ n * 4194304) ∧ (0 < y ∧ y ≤ n * 4194304) then g (cel x) (cel y) else 0 := by
  unfold gd stp; split_ifs <;> simp_all

theorem gd_symm (h : ∀ i < n, ∀ k < n, g i k = g k i) (x y : ℝ) : gd n g x y = gd n g y x := by
  rw [gd_eq, gd_eq]
  by_cases h1 : 0 < x ∧ x ≤ n * 4194304 <;> by_cases h2 : 0 < y ∧ y ≤ n * 4194304 <;> simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false]
  exact h _ (cel_lt h1.1 h1.2) _ (cel_lt h2.1 h2.2)

theorem gd_nonneg (h : ∀ i k, 0 ≤ g i k) (x y : ℝ) : 0 ≤ gd n g x y := by rw [gd_eq]; split_ifs; exacts [h _ _, le_rfl]

theorem measurable_gd (n : ℕ) (g : ℕ → ℕ → ℝ) : Measurable (fun q : ℝ × ℝ => gd n g q.1 q.2) := by
  simp only [gd_eq]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_snd)
  · exact (measurable_of_countable (fun q : ℕ × ℕ => g q.1 q.2)).comp ((measurable_cel.comp measurable_fst).prodMk (measurable_cel.comp measurable_snd))

theorem integrable_gd (n : ℕ) (g : ℕ → ℕ → ℝ) : Integrable (fun q : ℝ × ℝ => gd n g q.1 q.2) := by
  have hb : ∀ q : ℝ × ℝ, ‖gd n g q.1 q.2‖ ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, |g i k| := by
    intro q; rw [gd_eq]; split_ifs with h
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range n, |g i k|) (fun _ _ => by positivity) (Finset.mem_range.2 (cel_lt h.1.1 h.1.2)))
      exact Finset.single_le_sum (f := fun k => |g (cel q.1) k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (cel_lt h.2.1 h.2.2))
    · simp only [norm_zero]; positivity
  have : (fun q : ℝ × ℝ => gd n g q.1 q.2) = (Ioc (0:ℝ) (n * 4194304) ×ˢ Ioc (0:ℝ) (n * 4194304)).indicator (fun q : ℝ × ℝ => gd n g q.1 q.2) := by
    funext q; by_cases h : q ∈ Ioc (0:ℝ) (n * 4194304) ×ˢ Ioc (0:ℝ) (n * 4194304)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, gd_eq]; exact ite_eq_right_of_eq_false _ _ (eq_false h)
  rw [this, integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)]
  refine Measure.integrableOn_of_bounded (M := ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, |g i k|) ?_ (measurable_gd n g).aestronglyMeasurable (Filter.Eventually.of_forall hb)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne

theorem integrable_gd_left (y : ℝ) : Integrable (fun x => gd n g x y) := integrable_stp _ _
theorem integrable_gd_right (x : ℝ) : Integrable (fun y => gd n g x y) := by
  unfold gd stp
  by_cases h : 0 < x ∧ x ≤ n * 4194304
  · simp only [h, and_self, ite_true]; exact integrable_stp n (g (cel x))
  · simp only [h, ite_false]; exact integrable_zero _ _ _

/-- signed indicator of the interval from `a` to `b` -/
noncomputable def sg (a b x : ℝ) : ℝ := (if a < x ∧ x ≤ b then 1 else 0) - (if b < x ∧ x ≤ a then 1 else 0)

theorem abs_sg_le (a b x : ℝ) : |sg a b x| ≤ 1 := by
  unfold sg
  split_ifs with h1 h2 <;> first | (exfalso; linarith [h1.1, h1.2, h2.1, h2.2]) | norm_num

theorem integral_sg {f : ℝ → ℝ} (hf : Integrable f) (a b : ℝ) : ∫ x, sg a b x * f x = ∫ x in a..b, f x := by
  have e : ∀ x, sg a b x * f x = (Ioc a b).indicator f x - (Ioc b a).indicator f x := by
    intro x; unfold sg indicator; simp only [mem_Ioc]; split_ifs <;> ring
  simp only [e]
  rw [integral_sub (hf.indicator measurableSet_Ioc) (hf.indicator measurableSet_Ioc), integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rfl

theorem measurable_sg {α : Type*} [MeasurableSpace α] {u v w : α → ℝ} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) : Measurable (fun a => sg (u a) (v a) (w a)) := by
  unfold sg
  exact (Measurable.ite ((measurableSet_lt hu hw).inter (measurableSet_le hw hv)) measurable_const measurable_const).sub
    (Measurable.ite ((measurableSet_lt hv hw).inter (measurableSet_le hw hu)) measurable_const measurable_const)

/-- a measurable factor of absolute value at most 1 keeps the density integrable -/
theorem integrable_mul_gd {h : ℝ × ℝ → ℝ} (hm : Measurable h) (hb : ∀ q, |h q| ≤ 1) : Integrable (fun q : ℝ × ℝ => h q * gd n g q.1 q.2) := by
  refine (integrable_gd n g).mono (hm.mul (measurable_gd n g)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb q)

theorem abs_ite_sg_le (p : Prop) [Decidable p] (a b x : ℝ) : |if p then sg a b x else 0| ≤ 1 := by
  split_ifs; exacts [abs_sg_le _ _ _, by simp]

/-- a vertical strip between two graphs over `(a,b]` -/
theorem strip_v {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun q : ℝ × ℝ => (if a < q.2 ∧ q.2 ≤ b then sg (u q.2) (v q.2) q.1 else 0) * gd n g q.1 q.2) ∧
    ∫ q : ℝ × ℝ, (if a < q.2 ∧ q.2 ≤ b then sg (u q.2) (v q.2) q.1 else 0) * gd n g q.1 q.2 = ∫ y in a..b, ∫ x in u y..v y, gd n g x y := by
  have hi : Integrable (fun q : ℝ × ℝ => (if a < q.2 ∧ q.2 ≤ b then sg (u q.2) (v q.2) q.1 else 0) * gd n g q.1 q.2) :=
    integrable_mul_gd (Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (measurable_sg (hu.comp measurable_snd) (hv.comp measurable_snd) measurable_fst) measurable_const) (fun q => abs_ite_sg_le _ _ _ _)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1; funext y
  by_cases h : a < y ∧ y ≤ b
  · rw [indicator_of_mem (show y ∈ Ioc a b from h)]
    simp only [h, and_self, ite_true]
    exact integral_sg (integrable_gd_left y) _ _
  · rw [indicator_of_notMem (show y ∉ Ioc a b from h)]
    simp only [h, ite_false, zero_mul, integral_zero]

/-- a horizontal strip between two graphs over `(a,b]` -/
theorem strip_h {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun q : ℝ × ℝ => (if a < q.1 ∧ q.1 ≤ b then sg (u q.1) (v q.1) q.2 else 0) * gd n g q.1 q.2) ∧
    ∫ q : ℝ × ℝ, (if a < q.1 ∧ q.1 ≤ b then sg (u q.1) (v q.1) q.2 else 0) * gd n g q.1 q.2 = ∫ x in a..b, ∫ y in u x..v x, gd n g x y := by
  have hi : Integrable (fun q : ℝ × ℝ => (if a < q.1 ∧ q.1 ≤ b then sg (u q.1) (v q.1) q.2 else 0) * gd n g q.1 q.2) :=
    integrable_mul_gd (Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      (measurable_sg (hu.comp measurable_fst) (hv.comp measurable_fst) measurable_snd) measurable_const) (fun q => abs_ite_sg_le _ _ _ _)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  congr 1; funext x
  by_cases h : a < x ∧ x ≤ b
  · rw [indicator_of_mem (show x ∈ Ioc a b from h)]
    simp only [h, and_self, ite_true]
    exact integral_sg (integrable_gd_right x) _ _
  · rw [indicator_of_notMem (show x ∉ Ioc a b from h)]
    simp only [h, ite_false, zero_mul, integral_zero]
end SqCover
