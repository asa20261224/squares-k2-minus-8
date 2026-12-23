import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # Packings of unit squares in a square: the definitions of the problem, and the obvious packing -/
namespace SqCover
open Set

/-- The closed unit square with centre `c`, rotated by the angle `θ`. -/
def unitSquare (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {q | |(q.1 - c.1) * Real.cos θ + (q.2 - c.2) * Real.sin θ| ≤ 1 / 2 ∧ |(q.2 - c.2) * Real.cos θ - (q.1 - c.1) * Real.sin θ| ≤ 1 / 2}

/-- `n` unit squares fit in the square `[0,L]²`: they lie in it, and their interiors are pairwise disjoint. -/
def Packs (n : ℕ) (L : ℝ) : Prop :=
  ∃ (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ), (∀ i, unitSquare (c i) (θ i) ⊆ Icc 0 L ×ˢ Icc 0 L) ∧
    ∀ i j, i ≠ j → Disjoint (interior (unitSquare (c i) (θ i))) (interior (unitSquare (c j) (θ j)))

/-- A check of the definition: `unitSquare c θ` is the square `[-1/2,1/2]²`, turned by the angle `θ` about the origin and then moved by `c`. -/
theorem unitSquare_eq_image (c : ℝ × ℝ) (θ : ℝ) : unitSquare c θ =
    (fun p : ℝ × ℝ => (c.1 + (p.1 * Real.cos θ - p.2 * Real.sin θ), c.2 + (p.1 * Real.sin θ + p.2 * Real.cos θ))) '' (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 2)) (1 / 2)) := by
  have h := Real.cos_sq_add_sin_sq θ
  ext q
  simp only [unitSquare, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨((q.1 - c.1) * Real.cos θ + (q.2 - c.2) * Real.sin θ, (q.2 - c.2) * Real.cos θ - (q.1 - c.1) * Real.sin θ), ⟨h1, h2⟩, Prod.ext ?_ ?_⟩ <;> simp only
    · linear_combination (q.1 - c.1) * h
    · linear_combination (q.2 - c.2) * h
  · rintro ⟨p, h1, rfl⟩
    simp only
    rw [show (c.1 + (p.1 * Real.cos θ - p.2 * Real.sin θ) - c.1) * Real.cos θ + (c.2 + (p.1 * Real.sin θ + p.2 * Real.cos θ) - c.2) * Real.sin θ = p.1 by
        linear_combination p.1 * h,
      show (c.2 + (p.1 * Real.sin θ + p.2 * Real.cos θ) - c.2) * Real.cos θ - (c.1 + (p.1 * Real.cos θ - p.2 * Real.sin θ) - c.1) * Real.sin θ = p.2 by
        linear_combination p.2 * h]
    exact h1

/-- up to `K²` unit squares fit in a square of side `K` -/
theorem packs_grid {n K : ℕ} (h : n ≤ K ^ 2) : Packs n K := by
  have hsq : ∀ a b : ℕ, unitSquare ((a:ℝ) + 1 / 2, (b:ℝ) + 1 / 2) 0 = Icc (a:ℝ) (a + 1) ×ˢ Icc (b:ℝ) (b + 1) := by
    intro a b; ext q
    simp only [unitSquare, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, sub_zero, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine ⟨fun i => (((i.1 % K : ℕ) : ℝ) + 1 / 2, ((i.1 / K : ℕ) : ℝ) + 1 / 2), fun _ => 0, fun i => ?_, fun i j hij => ?_⟩
  · rw [hsq]
    have hi : i.1 < K * K := by have := i.2; nlinarith
    have hK : 0 < K := by rcases Nat.eq_zero_or_pos K with h0 | h0; · subst h0; omega
                          · exact h0
    have h1 : ((i.1 % K : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast Nat.mod_lt _ hK
    have h2 : ((i.1 / K : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast (Nat.div_lt_iff_lt_mul hK).2 hi
    exact prod_mono (Icc_subset_Icc (Nat.cast_nonneg _) h1) (Icc_subset_Icc (Nat.cast_nonneg _) h2)
  · rw [hsq, hsq, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_Icc, interior_Icc, Set.disjoint_left]
    rintro q ⟨h1, h2⟩ ⟨h3, h4⟩
    have e : ∀ {a b : ℕ} {x : ℝ}, x ∈ Ioo (a:ℝ) (a + 1) → x ∈ Ioo (b:ℝ) (b + 1) → a = b := by
      intro a b x ha hb
      have g1 : (a:ℝ) < b + 1 := ha.1.trans hb.2
      have g2 : (b:ℝ) < a + 1 := hb.1.trans ha.2
      have g1 : a < b + 1 := by exact_mod_cast g1
      have g2 : b < a + 1 := by exact_mod_cast g2
      omega
    apply hij; apply Fin.ext
    rw [← Nat.div_add_mod i.1 K, ← Nat.div_add_mod j.1 K, e h1 h3, e h2 h4]
end SqCover
