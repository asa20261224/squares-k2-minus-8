import SqCover.Table
/-! Step functions with period 12: integrals and first moments over a full period. -/
namespace SqCover
open MeasureTheory Set

theorem exists_floor {x : ℝ} (h : 0 ≤ x) : ∃ i : ℕ, (i:ℝ) * 4194304 ≤ x ∧ x < (i + 1) * 4194304 := by
  refine ⟨⌊x / 4194304⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (a := x / 4194304) (by positivity)
    rwa [le_div_iff₀ (by norm_num)] at this
  · have := Nat.lt_floor_add_one (x / 4194304)
    rwa [div_lt_iff₀ (by norm_num)] at this

theorem Stp_in {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x : ℝ} (h0 : (k:ℝ) * 4194304 ≤ x) (h1 : x ≤ (k + 1) * 4194304) :
    Stp n a x = (∑ l ∈ Finset.range k, a l) * 4194304 + a k * (x - k * 4194304) := by
  have h := Stp_sub n a (k * 4194304) x
  rw [stp_cell a hk le_rfl h0 h1, Stp_grid n a k hk.le] at h; linarith

theorem Mom_in {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x : ℝ} (h0 : (k:ℝ) * 4194304 ≤ x) (h1 : x ≤ (k + 1) * 4194304) :
    Mom n a x = (∑ l ∈ Finset.range k, (2 * l + 1) * a l) * 4194304 ^ 2 + a k * (x ^ 2 - (k * 4194304) ^ 2) := by
  have h := Mom_sub n a (k * 4194304) x
  rw [mom_cell a hk le_rfl h0 h1, Mom_grid n a k hk.le] at h; linarith

variable {a : ℕ → ℝ}

theorem sum_shift (h : ∀ i, a (i + 12) = a i) (i : ℕ) : ∑ m ∈ Finset.range 12, a (i + m) = ∑ m ∈ Finset.range 12, a m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have e := h i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add, Nat.add_assoc, Nat.reduceAdd] at e ⊢
    rw [e]; ring

/-- the integral over a period -/
theorem per_int (h : ∀ i, a (i + 12) = a i) {n : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x + 13 * 4194304 ≤ n * 4194304) :
    Stp n a (x + 12 * 4194304) - Stp n a x = 4194304 * ∑ m ∈ Finset.range 12, a m := by
  obtain ⟨i, i0, i1⟩ := exists_floor h0
  have hn : i + 12 < n := by
    have : (i:ℝ) + 12 < n := by linarith
    exact_mod_cast this
  rw [Stp_in a hn (by push_cast; linarith) (by push_cast; linarith), Stp_in a (by omega : i < n) i0 i1.le, Finset.sum_range_add, sum_shift h, h i]
  push_cast; ring

/-- twice the first moment over the period that begins with cell `i` -/
def mu12 (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ m ∈ Finset.range 12, (2 * (m:ℝ) + 1) * a (i + m)

theorem mu12_succ (h : ∀ i, a (i + 12) = a i) (i : ℕ) : mu12 a (i + 1) = mu12 a i + 24 * a i - 2 * ∑ m ∈ Finset.range 12, a m := by
  rw [← sum_shift h i]
  have e := h i
  unfold mu12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, zero_add, Nat.add_assoc, Nat.reduceAdd] at e ⊢
  rw [e]; push_cast; ring

theorem mu12_shift (h : ∀ i, a (i + 12) = a i) (i : ℕ) : mu12 a (i + 12) = mu12 a i := by
  unfold mu12
  apply Finset.sum_congr rfl; intro m _
  rw [show i + 12 + m = i + m + 12 by omega, h]

/-- the first moment of the period that begins at `x` -/
noncomputable def mo (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∫ t in x..x + 12 * 4194304, (t - x) * stp n a t

theorem lin_int (n : ℕ) (a : ℕ → ℝ) (c x y : ℝ) : ∫ t in x..y, (t - c) * stp n a t = (Mom n a y - Mom n a x) / 2 - c * (Stp n a y - Stp n a x) := by
  rw [Mom_sub, Stp_sub, ← intervalIntegral.integral_const_mul c]
  have e : ∀ t, (t - c) * stp n a t = 2 * t * stp n a t * (1 / 2) - c * stp n a t := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_sub ((ii_mom' n a x y).mul_const _) ((intervalIntegrable_stp n a x y).const_mul _), intervalIntegral.integral_mul_const]
  ring

/-- the first moment is linear between the grid points -/
theorem mo_in (h : ∀ i, a (i + 12) = a i) {n i : ℕ} (hn : i + 13 < n) {x : ℝ} (i0 : (i:ℝ) * 4194304 ≤ x) (i1 : x ≤ (i + 1) * 4194304) :
    2 * mo n a x = 4194304 * (((i + 1) * 4194304 - x) * mu12 a i + (x - i * 4194304) * mu12 a (i + 1)) := by
  unfold mo
  rw [lin_int, mu12_succ h, per_int h (by have : (0:ℝ) ≤ i * 4194304 := by positivity
                                          linarith) (by have : ((i:ℝ) + 13) + 1 ≤ n := by exact_mod_cast hn
                                                        linarith)]
  rw [Mom_in a (by omega : i + 12 < n) (by push_cast; linarith) (by push_cast; linarith), Mom_in a (by omega : i < n) i0 i1, Finset.sum_range_add, h i]
  have e : ∑ m ∈ Finset.range 12, (2 * ((i + m : ℕ) : ℝ) + 1) * a (i + m) = mu12 a i + 2 * i * ∑ m ∈ Finset.range 12, a m := by
    rw [← sum_shift h i, Finset.mul_sum]; unfold mu12; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; push_cast; ring
  rw [e]; push_cast; ring
end SqCover
