import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
/-! The pinwheel inequality for indicator functions. -/
namespace SqCover

/-- The square `{L ≤ ξ ≤ R, B ≤ η ≤ T}` against the rectangle spanned by four reference corners `(x1,y1)` (left/top), `(x2,y2)`
(left/bottom), `(x3,y3)` (right/bottom), `(x4,y4)` (right/top) and one signed strip for each edge. `P1, …, P4` cover the
places near the corners where the inequality without them fails. -/
theorem pinwheel {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} {L R B T : ℝ → ℝ} {P1 P2 P3 P4 : ℝ → ℝ → Prop}
    [∀ a b, Decidable (P1 a b)] [∀ a b, Decidable (P2 a b)] [∀ a b, Decidable (P3 a b)] [∀ a b, Decidable (P4 a b)]
    (h12 : x1 ≤ x2) (h24 : x2 ≤ x4) (h43 : x4 ≤ x3) (k23 : y2 ≤ y3) (k31 : y3 ≤ y1) (k14 : y1 ≤ y4)
    (hL : Antitone L) (hR : Antitone R) (hB : Monotone B) (hT : Monotone T)
    (c1 : x2 ≤ R y3) (c2 : L y1 ≤ x4) (c3 : y3 ≤ T x4) (c4 : B x2 ≤ y1)
    (n1a : ∀ ξ η, L η < ξ → ξ ≤ x1 → T ξ < η → η ≤ y1 → P1 ξ η) (n1b : ∀ ξ η, x1 < ξ → ξ < L η → y1 < η → η ≤ T ξ → P1 ξ η)
    (n2a : ∀ ξ η, L η < ξ → ξ ≤ x2 → y2 < η → η < B ξ → P2 ξ η) (n2b : ∀ ξ η, x2 < ξ → ξ < L η → B ξ < η → η ≤ y2 → P2 ξ η)
    (n3a : ∀ ξ η, R η < ξ → ξ ≤ x3 → B ξ < η → η ≤ y3 → P3 ξ η) (n3b : ∀ ξ η, x3 < ξ → ξ ≤ R η → y3 < η → η < B ξ → P3 ξ η)
    (n4a : ∀ ξ η, x4 < ξ → ξ ≤ R η → T ξ < η → η ≤ y4 → P4 ξ η) (n4b : ∀ ξ η, R η < ξ → ξ ≤ x4 → y4 < η → η ≤ T ξ → P4 ξ η)
    (ξ η : ℝ) :
    (if y3 < η ∧ η ≤ y1 then ((if x2 < ξ ∧ ξ ≤ x4 then 1 else 0) - (if x4 < ξ ∧ ξ ≤ x2 then 1 else 0) : ℝ) else 0)
    + (if y2 < η ∧ η ≤ y1 then ((if L η < ξ ∧ ξ ≤ x2 then 1 else 0) - (if x2 < ξ ∧ ξ ≤ L η then 1 else 0) : ℝ) else 0)
    + (if y3 < η ∧ η ≤ y4 then ((if x4 < ξ ∧ ξ ≤ R η then 1 else 0) - (if R η < ξ ∧ ξ ≤ x4 then 1 else 0) : ℝ) else 0)
    + (if x2 < ξ ∧ ξ ≤ x3 then ((if B ξ < η ∧ η ≤ y3 then 1 else 0) - (if y3 < η ∧ η ≤ B ξ then 1 else 0) : ℝ) else 0)
    + (if x1 < ξ ∧ ξ ≤ x4 then ((if y1 < η ∧ η ≤ T ξ then 1 else 0) - (if T ξ < η ∧ η ≤ y1 then 1 else 0) : ℝ) else 0)
    ≤ (if L η ≤ ξ ∧ ξ ≤ R η ∧ B ξ ≤ η ∧ η ≤ T ξ then 1 else 0)
      + (if P1 ξ η then 1 else 0) + (if P2 ξ η then 1 else 0) + (if P3 ξ η then 1 else 0) + (if P4 ξ η then 1 else 0) := by
  have p1 : (0:ℝ) ≤ if P1 ξ η then 1 else 0 := by split_ifs <;> norm_num
  have p2 : (0:ℝ) ≤ if P2 ξ η then 1 else 0 := by split_ifs <;> norm_num
  have p3 : (0:ℝ) ≤ if P3 ξ η then 1 else 0 := by split_ifs <;> norm_num
  have p4 : (0:ℝ) ≤ if P4 ξ η then 1 else 0 := by split_ifs <;> norm_num
  have q0 : (0:ℝ) ≤ if L η ≤ ξ ∧ ξ ≤ R η ∧ B ξ ≤ η ∧ η ≤ T ξ then 1 else 0 := by split_ifs <;> norm_num
  have a1 : L η < ξ → ξ ≤ x1 → T ξ < η → η ≤ y1 → (1:ℝ) ≤ if P1 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n1a _ _ a b c d)]
  have a2 : x1 < ξ → ξ < L η → y1 < η → η ≤ T ξ → (1:ℝ) ≤ if P1 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n1b _ _ a b c d)]
  have a3 : L η < ξ → ξ ≤ x2 → y2 < η → η < B ξ → (1:ℝ) ≤ if P2 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n2a _ _ a b c d)]
  have a4 : x2 < ξ → ξ < L η → B ξ < η → η ≤ y2 → (1:ℝ) ≤ if P2 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n2b _ _ a b c d)]
  have a5 : R η < ξ → ξ ≤ x3 → B ξ < η → η ≤ y3 → (1:ℝ) ≤ if P3 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n3a _ _ a b c d)]
  have a6 : x3 < ξ → ξ ≤ R η → y3 < η → η < B ξ → (1:ℝ) ≤ if P3 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n3b _ _ a b c d)]
  have a7 : x4 < ξ → ξ ≤ R η → T ξ < η → η ≤ y4 → (1:ℝ) ≤ if P4 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n4a _ _ a b c d)]
  have a8 : R η < ξ → ξ ≤ x4 → y4 < η → η ≤ T ξ → (1:ℝ) ≤ if P4 ξ η then 1 else 0 := fun a b c d => by rw [ite_eq_left (n4b _ _ a b c d)]
  have m1 : η ≤ y3 → x2 ≤ R η := fun h => c1.trans (hR h)
  have m2 : y1 ≤ η → L η ≤ x4 := fun h => (hL h).trans c2
  have m3 : x4 ≤ ξ → y3 ≤ T ξ := fun h => c3.trans (hT h)
  have m4 : ξ ≤ x2 → B ξ ≤ y1 := fun h => (hB h).trans c4
  clear n1a n1b n2a n2b n3a n3b n4a n4b hL hR hB hT
  generalize (if P1 ξ η then (1:ℝ) else 0) = P1 at *
  generalize (if P2 ξ η then (1:ℝ) else 0) = P2 at *
  generalize (if P3 ξ η then (1:ℝ) else 0) = P3 at *
  generalize (if P4 ξ η then (1:ℝ) else 0) = P4 at *
  generalize L η = l at *
  generalize R η = r at *
  generalize B ξ = b at *
  generalize T ξ = t at *
  rcases le_or_gt ξ x2 with hx | hx <;> rcases le_or_gt ξ x4 with hx' | hx' <;>
    rcases le_or_gt η y3 with hy | hy <;> rcases le_or_gt η y1 with hy' | hy' <;> try linarith
  all_goals grind
end SqCover
