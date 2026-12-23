import SqCover.Final
/-! Increasing piecewise linear functions that are given by a table. -/
namespace SqCover

/-- `Φ` has slope `a k` on the cell `[k U, (k+1) U]` and the value `p k * U` at `k U` -/
structure Pwl (n : ℕ) (a p : ℕ → ℕ) (Φ : ℝ → ℝ) : Prop where
  cell : ∀ k < n, ∀ x : ℝ, (k:ℝ) * 4194304 ≤ x → x ≤ (k + 1) * 4194304 → Φ x = p k * 4194304 + a k * (x - k * 4194304)

theorem natdiff (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a:ℝ) - b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_left (by have : (a:ℝ) ≤ b := by exact_mod_cast h
                                                 linarith)]; simp
  · rw [Nat.cast_sub h, max_eq_right (by have : (b:ℝ) ≤ a := by exact_mod_cast h
                                         linarith)]

namespace Pwl
variable {n : ℕ} {a p : ℕ → ℕ} {Φ : ℝ → ℝ}

theorem grid (h : Pwl n a p Φ) {k : ℕ} (hk : k < n) : Φ (k * 4194304) = p k * 4194304 := by
  rw [h.cell k hk _ le_rfl (by linarith)]; ring

theorem succ (h : Pwl n a p Φ) {k : ℕ} (hk : k + 1 < n) : (p (k + 1) : ℝ) * 4194304 = p k * 4194304 + a k * 4194304 := by
  have := h.grid hk
  rw [← this, h.cell k (by omega) _ (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring

theorem nat (h : Pwl n a p Φ) {v : ℕ} (hv : v / U < n) : Φ v = lin p a v := by
  have e : v = v / U * U + v % U := by have := Nat.div_add_mod v U; rw [mul_comm] at this; exact this.symm
  have e' : (v:ℝ) = (v / U : ℕ) * 4194304 + (v % U : ℕ) := by exact_mod_cast e
  have hlt : (v % U : ℕ) ≤ (4194304:ℝ) := by exact_mod_cast (Nat.mod_lt v (by norm_num : 0 < U)).le
  have h0 : (0:ℝ) ≤ (v % U : ℕ) := Nat.cast_nonneg _
  rw [h.cell (v / U) hv v (by linarith) (by linarith)]
  unfold lin; push_cast
  rw [show (v:ℝ) - (v / U : ℕ) * 4194304 = (v % U : ℕ) by linarith]

theorem kink_ub (h : Pwl n a p Φ) {i : ℕ} (hi : 1 ≤ i) (hn : i + 1 < n) {x : ℝ} (h0 : ((i:ℝ) - 1) * 4194304 ≤ x) (h1 : x ≤ ((i:ℝ) + 2) * 4194304) :
    Φ x ≤ p i * 4194304 + (x - i * 4194304) * a i + max 0 (x - (i + 1) * 4194304) * (a (i + 1) - a i : ℕ) + max 0 (i * 4194304 - x) * (a i - a (i - 1) : ℕ) := by
  have k1 : ∀ y : ℝ, (0:ℝ) ≤ max 0 y := fun y => le_max_left _ _
  have k2 : ∀ y : ℝ, y ≤ max 0 y := fun y => le_max_right _ _
  have d1 := Nat.cast_nonneg (α := ℝ) (a (i + 1) - a i)
  have d2 := Nat.cast_nonneg (α := ℝ) (a i - a (i - 1))
  rcases le_total x (i * 4194304) with hx | hx
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    push_cast at *
    have s := h.succ (k := j) (by omega)
    have e := h.cell j (by omega) x (by linarith) (by linarith)
    rw [e]
    have m1 := mul_nonneg (k1 (x - (j + 1 + 1) * 4194304)) d1
    have m2 : (((j:ℝ) + 1) * 4194304 - x) * (a (j + 1) - a j) ≤ max 0 (((j:ℝ) + 1) * 4194304 - x) * (a (j + 1) - a j : ℕ) := by
      rw [max_eq_right (by linarith), natdiff]; exact mul_le_mul_of_nonneg_left (k2 _) (by linarith)
    linarith
  · rcases le_total x ((i + 1) * 4194304) with hx' | hx'
    · have e := h.cell i (by omega) x hx hx'
      rw [e]
      have m1 := mul_nonneg (k1 (x - (i + 1) * 4194304)) d1
      have m2 := mul_nonneg (k1 (i * 4194304 - x)) d2
      linarith
    · have s := h.succ (k := i) hn
      have e := h.cell (i + 1) hn x (by push_cast; linarith) (by push_cast; linarith)
      rw [e]; push_cast
      have m1 : (x - (i + 1) * 4194304) * ((a (i + 1) : ℝ) - a i) ≤ max 0 (x - (i + 1) * 4194304) * (a (i + 1) - a i : ℕ) := by
        rw [max_eq_right (by linarith), natdiff]; exact mul_le_mul_of_nonneg_left (k2 _) (by linarith)
      have m2 := mul_nonneg (k1 (i * 4194304 - x)) d2
      linarith

theorem kink_lb (h : Pwl n a p Φ) {i : ℕ} (hi : 1 ≤ i) (hn : i + 1 < n) {x : ℝ} (h0 : ((i:ℝ) - 1) * 4194304 ≤ x) (h1 : x ≤ ((i:ℝ) + 2) * 4194304) :
    p i * 4194304 + (x - i * 4194304) * a i - max 0 (x - (i + 1) * 4194304) * (a i - a (i + 1) : ℕ) - max 0 (i * 4194304 - x) * (a (i - 1) - a i : ℕ) ≤ Φ x := by
  have k1 : ∀ y : ℝ, (0:ℝ) ≤ max 0 y := fun y => le_max_left _ _
  have k2 : ∀ y : ℝ, y ≤ max 0 y := fun y => le_max_right _ _
  have d1 := Nat.cast_nonneg (α := ℝ) (a i - a (i + 1))
  have d2 := Nat.cast_nonneg (α := ℝ) (a (i - 1) - a i)
  rcases le_total x (i * 4194304) with hx | hx
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    push_cast at *
    have s := h.succ (k := j) (by omega)
    have e := h.cell j (by omega) x (by linarith) (by linarith)
    rw [e]
    have m1 := mul_nonneg (k1 (x - (j + 1 + 1) * 4194304)) d1
    have m2 : (((j:ℝ) + 1) * 4194304 - x) * (a j - a (j + 1)) ≤ max 0 (((j:ℝ) + 1) * 4194304 - x) * (a j - a (j + 1) : ℕ) := by
      rw [max_eq_right (by linarith), natdiff]; exact mul_le_mul_of_nonneg_left (k2 _) (by linarith)
    linarith
  · rcases le_total x ((i + 1) * 4194304) with hx' | hx'
    · have e := h.cell i (by omega) x hx hx'
      rw [e]
      have m1 := mul_nonneg (k1 (x - (i + 1) * 4194304)) d1
      have m2 := mul_nonneg (k1 (i * 4194304 - x)) d2
      linarith
    · have s := h.succ (k := i) hn
      have e := h.cell (i + 1) hn x (by push_cast; linarith) (by push_cast; linarith)
      rw [e]; push_cast
      have m1 : (x - (i + 1) * 4194304) * ((a i : ℝ) - a (i + 1)) ≤ max 0 (x - (i + 1) * 4194304) * (a i - a (i + 1) : ℕ) := by
        rw [max_eq_right (by linarith), natdiff]; exact mul_le_mul_of_nonneg_left (k2 _) (by linarith)
      have m2 := mul_nonneg (k1 (i * 4194304 - x)) d2
      linarith
end Pwl
end SqCover
