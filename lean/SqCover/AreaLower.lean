import SqCover.Area
/-! A lower bound for the area mass of a square, with one integral along each edge. -/
namespace SqCover
open MeasureTheory Set

variable {n : ℕ} {g : ℕ → ℕ → ℝ}

/-- mass density of the row `y` left of `x` -/
noncomputable def GG (n : ℕ) (g : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := ∫ t in (0:ℝ)..x, gd n g t y
/-- mass of `[0,x] × [0,y]` -/
noncomputable def MM (n : ℕ) (g : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ := ∫ s in (0:ℝ)..y, GG n g x s

theorem GG_sub (x x' y : ℝ) : ∫ t in x..x', gd n g t y = GG n g x' y - GG n g x y :=
  (intervalIntegral.integral_interval_sub_left (integrable_gd_left y).intervalIntegrable (integrable_gd_left y).intervalIntegrable).symm

theorem GG_sub' (hs : ∀ i < n, ∀ k < n, g i k = g k i) (y y' x : ℝ) : ∫ t in y..y', gd n g x t = GG n g y' x - GG n g y x := by
  rw [← GG_sub]; congr 1; funext t; exact gd_symm hs _ _

theorem integrable_GG {u : ℝ → ℝ} (hu : Measurable u) : Integrable (fun y => GG n g (u y) y) := by
  have h := integrable_mul_gd (n := n) (g := g) (h := fun q : ℝ × ℝ => sg 0 (u q.2) q.1)
    (measurable_sg measurable_const (hu.comp measurable_snd) measurable_fst) (fun q => abs_sg_le _ _ _)
  rw [Measure.volume_eq_prod] at h
  have := h.integral_prod_right
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  exact integral_sg (integrable_gd_left y) 0 (u y)

theorem ii_GG {u : ℝ → ℝ} (hu : Measurable u) (a b : ℝ) : IntervalIntegrable (fun y => GG n g (u y) y) volume a b := (integrable_GG hu).intervalIntegrable

theorem MM_sub (x y y' : ℝ) : ∫ s in y..y', GG n g x s = MM n g x y' - MM n g x y :=
  (intervalIntegral.integral_interval_sub_left (ii_GG measurable_const _ _) (ii_GG measurable_const _ _)).symm

theorem MM_symm (hs : ∀ i < n, ∀ k < n, g i k = g k i) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : MM n g x y = MM n g y x := by
  have h1 := (strip_v (n := n) (g := g) (u := fun _ => 0) (v := fun _ => x) measurable_const measurable_const hy).2
  have h2 := (strip_h (n := n) (g := g) (u := fun _ => 0) (v := fun _ => y) measurable_const measurable_const hx).2
  have e1 : ∫ s in (0:ℝ)..y, ∫ t in (0:ℝ)..x, gd n g t s = MM n g x y := rfl
  have e2 : ∫ t in (0:ℝ)..x, ∫ s in (0:ℝ)..y, gd n g t s = MM n g y x := by
    unfold MM GG; congr 1; funext t; congr 1; funext s; exact gd_symm hs _ _
  rw [← e1, ← e2, ← h1, ← h2]
  congr 1; funext q; congr 1
  have e : ∀ {a b : ℝ}, 0 ≤ a → sg 0 a b = if 0 < b ∧ b ≤ a then 1 else 0 := by
    intro a b ha; unfold sg
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : a < b ∧ b ≤ 0 => by linarith [h.1, h.2])), sub_zero]
  rw [e hx, e hy]
  by_cases p1 : 0 < q.1 ∧ q.1 ≤ x <;> by_cases p2 : 0 < q.2 ∧ q.2 ≤ y <;> simp only [p1, p2, and_self, ite_true, ite_false]

open Classical in
theorem area_lower (hg : ∀ i k, 0 ≤ g i k) (hs : ∀ i < n, ∀ k < n, g i k = g k i) {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} {L R B T : ℝ → ℝ} {S1 S2 S3 S4 Q : Set (ℝ × ℝ)}
    (x10 : 0 ≤ x1) (y20 : 0 ≤ y2)
    (h12 : x1 ≤ x2) (h24 : x2 ≤ x4) (h43 : x4 ≤ x3) (k23 : y2 ≤ y3) (k31 : y3 ≤ y1) (k14 : y1 ≤ y4)
    (hL : Antitone L) (hR : Antitone R) (hB : Monotone B) (hT : Monotone T)
    (mQ : MeasurableSet Q) (m1 : MeasurableSet S1) (m2 : MeasurableSet S2) (m3 : MeasurableSet S3) (m4 : MeasurableSet S4)
    (hQ : ∀ ξ η, L η ≤ ξ → ξ ≤ R η → B ξ ≤ η → η ≤ T ξ → (ξ, η) ∈ Q)
    (c1 : x2 ≤ R y3) (c2 : L y1 ≤ x4) (c3 : y3 ≤ T x4) (c4 : B x2 ≤ y1)
    (n1a : ∀ ξ η, L η < ξ → ξ ≤ x1 → T ξ < η → η ≤ y1 → (ξ, η) ∈ S1) (n1b : ∀ ξ η, x1 < ξ → ξ < L η → y1 < η → η ≤ T ξ → (ξ, η) ∈ S1)
    (n2a : ∀ ξ η, L η < ξ → ξ ≤ x2 → y2 < η → η < B ξ → (ξ, η) ∈ S2) (n2b : ∀ ξ η, x2 < ξ → ξ < L η → B ξ < η → η ≤ y2 → (ξ, η) ∈ S2)
    (n3a : ∀ ξ η, R η < ξ → ξ ≤ x3 → B ξ < η → η ≤ y3 → (ξ, η) ∈ S3) (n3b : ∀ ξ η, x3 < ξ → ξ ≤ R η → y3 < η → η < B ξ → (ξ, η) ∈ S3)
    (n4a : ∀ ξ η, x4 < ξ → ξ ≤ R η → T ξ < η → η ≤ y4 → (ξ, η) ∈ S4) (n4b : ∀ ξ η, R η < ξ → ξ ≤ x4 → y4 < η → η ≤ T ξ → (ξ, η) ∈ S4) :
    MM n g x1 y1 + MM n g x3 y3 - MM n g x2 y2 - MM n g x4 y4 - (∫ y in y2..y1, GG n g (L y) y) + (∫ y in y3..y4, GG n g (R y) y)
      - (∫ x in x2..x3, GG n g (B x) x) + (∫ x in x1..x4, GG n g (T x) x)
      ≤ (∫ q in Q, gd n g q.1 q.2) + (∫ q in S1, gd n g q.1 q.2) + (∫ q in S2, gd n g q.1 q.2) + (∫ q in S3, gd n g q.1 q.2) + (∫ q in S4, gd n g q.1 q.2) := by
  obtain ⟨iC, eC⟩ := strip_v (n := n) (g := g) (u := fun _ => x2) (v := fun _ => x4) measurable_const measurable_const k31
  obtain ⟨iL, eL⟩ := strip_v (n := n) (g := g) (u := L) (v := fun _ => x2) hL.measurable measurable_const (k23.trans k31)
  obtain ⟨iR, eR⟩ := strip_v (n := n) (g := g) (u := fun _ => x4) (v := R) measurable_const hR.measurable (k31.trans k14)
  obtain ⟨iB, eB⟩ := strip_h (n := n) (g := g) (u := B) (v := fun _ => y3) hB.measurable measurable_const (h24.trans h43)
  obtain ⟨iT, eT⟩ := strip_h (n := n) (g := g) (u := fun _ => y1) (v := T) measurable_const hT.measurable (h12.trans h24)
  have iset : ∀ S : Set (ℝ × ℝ), MeasurableSet S → Integrable (S.indicator (fun q : ℝ × ℝ => gd n g q.1 q.2)) := fun S mS => (integrable_gd n g).indicator mS
  have key := integral_mono ((((iC.add iL).add iR).add iB).add iT) ((((iset Q mQ).add (iset S1 m1)).add (iset S2 m2)).add (iset S3 m3) |>.add (iset S4 m4)) (by
    intro q
    have p := pinwheel (P1 := fun a b => (a, b) ∈ S1) (P2 := fun a b => (a, b) ∈ S2) (P3 := fun a b => (a, b) ∈ S3) (P4 := fun a b => (a, b) ∈ S4)
      h12 h24 h43 k23 k31 k14 hL hR hB hT c1 c2 c3 c4 n1a n1b n2a n2b n3a n3b n4a n4b q.1 q.2
    have p := mul_le_mul_of_nonneg_right p (gd_nonneg (n := n) hg q.1 q.2)
    have ei : ∀ S : Set (ℝ × ℝ), S.indicator (fun q : ℝ × ℝ => gd n g q.1 q.2) q = (if q ∈ S then 1 else 0) * gd n g q.1 q.2 := by
      intro S; unfold indicator; split_ifs <;> simp
    have eq : (if L q.2 ≤ q.1 ∧ q.1 ≤ R q.2 ∧ B q.1 ≤ q.2 ∧ q.2 ≤ T q.1 then (1:ℝ) else 0) * gd n g q.1 q.2 ≤ (if q ∈ Q then 1 else 0) * gd n g q.1 q.2 := by
      apply mul_le_mul_of_nonneg_right _ (gd_nonneg hg _ _)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hQ _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2) h2
      · exact zero_le_one
      · exact le_rfl
    simp only [Pi.add_apply, ei]
    simp only [add_mul, Prod.mk.eta] at p
    unfold sg
    linarith)
  rw [integral_add' (((iC.add iL).add iR).add iB) iT, integral_add' ((iC.add iL).add iR) iB, integral_add' (iC.add iL) iR, integral_add' iC iL,
    integral_add' ((((iset Q mQ).add (iset S1 m1)).add (iset S2 m2)).add (iset S3 m3)) (iset S4 m4), integral_add' (((iset Q mQ).add (iset S1 m1)).add (iset S2 m2)) (iset S3 m3),
    integral_add' ((iset Q mQ).add (iset S1 m1)) (iset S2 m2), integral_add' (iset Q mQ) (iset S1 m1), integral_indicator mQ, integral_indicator m1, integral_indicator m2,
    integral_indicator m3, integral_indicator m4, eC, eL, eR, eB, eT] at key
  simp only [GG_sub, GG_sub' hs] at key
  rw [intervalIntegral.integral_sub (ii_GG measurable_const _ _) (ii_GG measurable_const _ _), intervalIntegral.integral_sub (ii_GG measurable_const _ _) (ii_GG hL.measurable _ _),
    intervalIntegral.integral_sub (ii_GG hR.measurable _ _) (ii_GG measurable_const _ _), intervalIntegral.integral_sub (ii_GG measurable_const _ _) (ii_GG hB.measurable _ _),
    intervalIntegral.integral_sub (ii_GG hT.measurable _ _) (ii_GG measurable_const _ _)] at key
  simp only [MM_sub] at key
  have s1 := MM_symm (n := n) (g := g) hs (x := y3) (y := x3) (by linarith) (by linarith)
  have s2 := MM_symm (n := n) (g := g) hs (x := y3) (y := x2) (by linarith) (by linarith)
  have s3 := MM_symm (n := n) (g := g) hs (x := y1) (y := x4) (by linarith) (by linarith)
  have s4 := MM_symm (n := n) (g := g) hs (x := y1) (y := x1) (by linarith) (by linarith)
  linarith
end SqCover
