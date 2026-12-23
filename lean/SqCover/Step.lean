import SqCover.Pwl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
/-! Step functions on cells and their integrals. -/
namespace SqCover
open MeasureTheory Set

/-- the index `k` of the cell `(k U, (k+1) U]` that contains `x > 0` -/
noncomputable def cel (x : ℝ) : ℕ := ⌈x / 4194304⌉₊ - 1

theorem cel_eq {x : ℝ} {k : ℕ} (h0 : (k:ℝ) * 4194304 < x) (h1 : x ≤ (k + 1) * 4194304) : cel x = k := by
  have : ⌈x / 4194304⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [Nat.add_sub_cancel, lt_div_iff₀ (by norm_num)]; exact h0
    · rw [div_le_iff₀ (by norm_num)]; push_cast; exact h1
  unfold cel; omega

theorem cel_spec {x : ℝ} (h0 : 0 < x) : (cel x : ℝ) * 4194304 < x ∧ x ≤ (cel x + 1) * 4194304 := by
  have h1 : 0 < ⌈x / 4194304⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2 : (cel x : ℝ) + 1 = ⌈x / 4194304⌉₊ := by unfold cel; rw [Nat.cast_sub h1]; push_cast; ring
  constructor
  · have := Nat.ceil_lt_add_one (a := x / 4194304) (by positivity)
    rw [← h2] at this
    have : (cel x : ℝ) < x / 4194304 := by linarith
    rwa [lt_div_iff₀ (by norm_num)] at this
  · rw [h2]; have := Nat.le_ceil (x / 4194304); rwa [div_le_iff₀ (by norm_num)] at this

theorem cel_lt {x : ℝ} {n : ℕ} (h0 : 0 < x) (h1 : x ≤ n * 4194304) : cel x < n := by
  have := (cel_spec h0).1
  have : (cel x : ℝ) < n := by nlinarith
  exact_mod_cast this

theorem measurable_cel : Measurable cel := by
  unfold cel
  exact (measurable_of_countable (fun n : ℕ => n - 1)).comp (Nat.measurable_ceil.comp (measurable_id.div_const _))

/-- the step function with value `a k` on cell `k < n`, zero elsewhere -/
noncomputable def stp (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := if 0 < x ∧ x ≤ n * 4194304 then a (cel x) else 0

theorem measurable_stp (n : ℕ) (a : ℕ → ℝ) : Measurable (stp n a) := by
  unfold stp
  exact Measurable.ite measurableSet_Ioc ((measurable_of_countable a).comp measurable_cel) measurable_const

theorem stp_nonneg {n : ℕ} {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) (x : ℝ) : 0 ≤ stp n a x := by unfold stp; split_ifs; exacts [h _, le_rfl]

theorem integrable_stp (n : ℕ) (a : ℕ → ℝ) : Integrable (stp n a) := by
  have hb : ∀ x, ‖stp n a x‖ ≤ ∑ k ∈ Finset.range n, |a k| := by
    intro x; unfold stp; split_ifs with h
    · exact Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (cel_lt h.1 h.2))
    · simp only [norm_zero]; positivity
  have : stp n a = (Ioc (0:ℝ) (n * 4194304)).indicator (stp n a) := by
    funext x; by_cases h : x ∈ Ioc (0:ℝ) (n * 4194304)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; unfold stp; exact ite_eq_right_of_eq_false _ _ (eq_false h)
  rw [this, integrable_indicator_iff measurableSet_Ioc]
  exact Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.range n, |a k|) measure_Ioc_lt_top.ne (measurable_stp n a).aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem intervalIntegrable_stp (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) : IntervalIntegrable (stp n a) volume x y := (integrable_stp n a).intervalIntegrable

theorem stp_cell {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x y : ℝ} (h0 : (k:ℝ) * 4194304 ≤ x) (hxy : x ≤ y) (h1 : y ≤ (k + 1) * 4194304) :
    ∫ t in x..y, stp n a t = a k * (y - x) := by
  have : ∫ t in x..y, stp n a t = ∫ _ in x..y, a k := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have t1 : (k:ℝ) * 4194304 < t := h0.trans_lt ht.1
    have t2 : t ≤ (k + 1) * 4194304 := ht.2.trans h1
    have t3 : 0 < t := lt_of_le_of_lt (by positivity) t1
    have t4 : t ≤ n * 4194304 := t2.trans (by
      have : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
      nlinarith)
    simp only [stp, t3, t4, and_self, ite_true, cel_eq t1 t2]
  rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- the integral from 0 -/
noncomputable def Stp (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, stp n a t

theorem Stp_sub (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) : Stp n a y - Stp n a x = ∫ t in x..y, stp n a t :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_stp _ _ _ _) (intervalIntegrable_stp _ _ _ _)

theorem Stp_grid (n : ℕ) (a : ℕ → ℝ) : ∀ k ≤ n, Stp n a (k * 4194304) = (∑ l ∈ Finset.range k, a l) * 4194304 := by
  intro k
  induction k with
  | zero => intro _; simp [Stp]
  | succ k ih =>
    intro hk
    have h := Stp_sub n a (k * 4194304) ((k + 1 : ℕ) * 4194304)
    rw [stp_cell a (by omega : k < n) le_rfl (by push_cast; linarith) (by push_cast; exact le_rfl), ih (by omega)] at h
    rw [Finset.sum_range_succ]; push_cast at h ⊢; linarith

theorem Stp_mono {n : ℕ} {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) {x y : ℝ} (hxy : x ≤ y) : Stp n a x ≤ Stp n a y := by
  have := Stp_sub n a x y
  have h2 : 0 ≤ ∫ t in x..y, stp n a t := intervalIntegral.integral_nonneg hxy (fun t _ => stp_nonneg h t)
  linarith

/-- the integral of a step function is the piecewise linear function of a table of partial sums -/
theorem pwl_Stp {n : ℕ} {a p : ℕ → ℕ} (hp : ∀ k < n, p k = ∑ l ∈ Finset.range k, a l) : Pwl n a p (Stp n (fun k => (a k : ℝ))) := by
  refine ⟨fun k hk x h0 h1 => ?_⟩
  have h := Stp_sub n (fun k => (a k : ℝ)) (k * 4194304) x
  rw [stp_cell _ hk le_rfl h0 h1, Stp_grid _ _ k hk.le] at h
  rw [hp k hk]; push_cast; linarith

/-- a table row of partial sums, from its recurrence -/
theorem partial_sums {n : ℕ} {a p : ℕ → ℕ} (h0 : p 0 = 0) (h : ∀ k, k + 1 < n → p (k + 1) = p k + a k) : ∀ k < n, p k = ∑ l ∈ Finset.range k, a l := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih => intro hk; rw [h k hk, ih (by omega), Finset.sum_range_succ]
end SqCover
