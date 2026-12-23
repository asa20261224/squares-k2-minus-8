import SqCover.StripRows
/-! The mass that an almost upright square in the periodic part gets from the lines. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab} {x2 y2 τ d : ℝ}

/-- a chord, with a smaller density -/
theorem chord_gen {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {I : ℕ} {lo hi : ℝ} {S : Set ℝ} (h : ∀ i : ℕ, lo < (i + 1) * 4194304 → (i:ℝ) * 4194304 < hi → a i ≤ at' T.ld T.s I i)
    (hS : ∀ y, lo ≤ y → y ≤ hi → y ∈ S) : Stp T.s a hi - Stp T.s a lo ≤ ∫ y in S, T.lnd I y := by
  rcases le_total lo hi with hle | hle
  · rw [Stp_sub]
    refine (stp_int_le (n := T.s) (b := fun k => (at' T.ld T.s I k : ℝ)) hle h).trans ?_
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_mono_set (integrable_lnd I).integrableOn (Filter.Eventually.of_forall fun _ => lnd_nonneg _ _)
      (Filter.Eventually.of_forall fun y hy => hS y hy.1.le hy.2)
  · have : Stp T.s a hi ≤ Stp T.s a lo := Stp_mono ha hle
    exact (by linarith : Stp T.s a hi - Stp T.s a lo ≤ 0).trans (integral_nonneg fun _ => lnd_nonneg _ _)

theorem pos_eq (I : ℕ) : pos I = (12 * I + 24) * 4194304 := by unfold pos ci; push_cast; ring

/-- The vertical lines. `X` is the first line on the right of the leftmost corner. -/
theorem vert_low (P : Per T) (D : Dir τ d) (x0 : 167 * 4194304 ≤ x2 - τ * d) (x1 : x2 - τ * d < 180 * 4194304)
    (y1 : y2 + d + τ * d ≤ 182 * 4194304) :
    ∃ X : ℝ, (∃ I : ℕ, X = (12 * I + 24) * 4194304) ∧ x2 - τ * d < X ∧ X ≤ x2 - τ * d + 12 * 4194304 ∧
      (x2 ≤ X → X ≤ x2 - τ * d + d → Stp T.s T.pv (y2 + τ * (X - x2) + ell τ) - Stp T.s T.pv (y2 + τ * (X - x2)) ≤
        ∑ I ∈ Finset.range T.K, T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) ∧
      (x2 - τ * d + d ≤ X → Stp T.s T.pv (y2 + d) - Stp T.s T.pv (y2 + τ * (X - x2)) ≤
        ∑ I ∈ Finset.range T.K, T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) ∧
      (X ≤ x2 → Stp T.s T.pv (y2 + τ * (X - x2) + ell τ) - Stp T.s T.pv (y2 + τ * (X + 12 * 4194304 - x2)) ≤
        ∑ I ∈ Finset.range T.K, T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0; have d12 := D.d12; have hd := D.hd; have hl := ell_pos τ
  have hp : 0 < 1 + τ ^ 2 := by positivity
  -- the line
  obtain ⟨I, i0, i1, X0, X1⟩ : ∃ I : ℕ, 12 ≤ I ∧ I ≤ 13 ∧ x2 - τ * d < (12 * I + 24) * 4194304 ∧ (12 * I + 24) * 4194304 ≤ x2 - τ * d + 12 * 4194304 := by
    rcases lt_or_ge (x2 - τ * d) (168 * 4194304) with h | h
    · exact ⟨12, le_rfl, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨13, by norm_num, le_rfl, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (12 * I + 24) * 4194304 := ⟨_, rfl⟩
  rw [← hX] at X0 X1
  have pX : pos I = X := by rw [pos_eq, hX]
  have pX' : pos (I + 1) = X + 12 * 4194304 := by rw [pos_eq, hX]; push_cast; ring
  have hv : ∀ J, 12 ≤ J → J ≤ 14 → ∀ hi : ℝ, hi ≤ 182 * 4194304 → ∀ lo : ℝ, ∀ i : ℕ, lo < (i + 1) * 4194304 → (i:ℝ) * 4194304 < hi → T.pv i ≤ at' T.ld T.s J i := by
    intro J h1 h2 hi h3 lo i _ h5
    exact P.v J h1 h2 i (by have := lt_of_cells (i := i) (k := 182) (by push_cast; linarith); omega)
  refine ⟨X, ⟨I, hX⟩, X0, X1, fun h1 h2 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · -- a full chord
    refine (chord_gen (T := T) (I := I) (S := {y | (pos I, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)}) pv_nonneg (hv I i0 (by omega) _ ?_ _) (fun y a b => ?_)).trans
      (Finset.single_le_sum (f := fun I => T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) (fun i _ => vert_nonneg _ _) (Finset.mem_range.2 (by rw [P.K]; omega)))
    · rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]
    · rw [mem_ofPred_eq, pX, mem_tilt]
      have : y2 ≤ y := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1)]
      refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 this)], ?_⟩, a, b⟩
      rw [hd] at b ⊢
      nlinarith [mul_nonneg t0.le (sub_nonneg.2 b), mul_nonneg hp.le (sub_nonneg.2 h2)]
  · -- the chord ends on the right edge
    refine (chord_gen (T := T) (I := I) (S := {y | (pos I, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)}) pv_nonneg (hv I i0 (by omega) _ (by linarith) _) (fun y a b => ?_)).trans
      (Finset.single_le_sum (f := fun I => T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) (fun i _ => vert_nonneg _ _) (Finset.mem_range.2 (by rw [P.K]; omega)))
    rw [mem_ofPred_eq, pX, mem_tilt]
    have h2 : x2 ≤ X := by linarith
    have : y2 ≤ y := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]
    refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 this)], ?_⟩, a, ?_⟩
    · nlinarith [mul_nonneg t0.le (sub_nonneg.2 b)]
    · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]
  · -- two chords
    obtain ⟨m, hm⟩ : ∃ m, m = y2 + (x2 - X) / τ := ⟨_, rfl⟩
    have hm' : τ * (m - y2) = x2 - X := by rw [hm]; field_simp; ring
    have m0 : y2 ≤ m := by rw [hm]; have := div_nonneg (sub_nonneg.2 h1) t0.le; linarith
    have m1 : m ≤ y2 + d := by
      by_contra hc; push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc t0]
    have c1 := chord_gen (T := T) (I := I) (lo := m) (hi := y2 + τ * (X - x2) + ell τ) (S := {y | (pos I, y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)}) pv_nonneg
      (hv I i0 (by omega) _ (by rw [hd]; nlinarith [mul_nonneg t0.le (by linarith : 0 ≤ x2 - τ * d + d - X)]) _) (fun y a b => by
        rw [mem_ofPred_eq, pX, mem_tilt]
        refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 a)], ?_⟩, ?_, b⟩
        · rw [hd] at b ⊢; nlinarith [mul_nonneg t0.le (sub_nonneg.2 b), mul_nonneg hp.le (by linarith : 0 ≤ x2 - τ * d + d - X)]
        · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1)])
    have c2 := chord_gen (T := T) (I := I + 1) (lo := y2 + τ * (X + 12 * 4194304 - x2)) (hi := m) (S := {y | (pos (I + 1), y) ∈ sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)}) pv_nonneg
      (hv (I + 1) (by omega) (by omega) _ (by linarith) _) (fun y a b => by
        have h2 : x2 ≤ X + 12 * 4194304 := by linarith
        have : y2 ≤ y := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]
        rw [mem_ofPred_eq, pX', mem_tilt]
        refine ⟨⟨by nlinarith [mul_nonneg t0.le (sub_nonneg.2 this)], ?_⟩, a, ?_⟩
        · nlinarith [mul_nonneg t0.le (sub_nonneg.2 b)]
        · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)])
    have s := two_terms (K := T.K) (J := I) (f := T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ))) (vert_nonneg _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [P.K]; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by rw [P.K]; omega))] at s
    unfold Tab.vert at s ⊢
    linarith

/-- the line near the top edge, if it lies below the leftmost corner -/
theorem hori_in (P : Per T) (D : Dir τ d) {j : ℕ} (hj : j ≤ 12) (x0 : 167 * 4194304 ≤ x2 - τ * d) (x1 : x2 ≤ 181 * 4194304)
    (h1 : y2 + τ * d ≤ (12 * j + 24) * 4194304) (h2 : (12 * j + 24) * 4194304 ≤ y2 + d) :
    4194304 * ∑ m ∈ Finset.range 12, T.pl j m ≤ T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) j := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0; have hl := ell_pos τ
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  obtain ⟨w, hw⟩ : ∃ w, w = x2 - τ * ((12 * j + 24) * 4194304 - y2) := ⟨_, rfl⟩
  have w0 : 167 * 4194304 ≤ w := by rw [hw]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]
  have w1 : w ≤ 181 * 4194304 := by rw [hw]; nlinarith [mul_nonneg t0.le (by linarith : 0 ≤ (12 * j + 24) * 4194304 - y2)]
  rw [← per_int (pl_per j) (n := T.s) (x := w) (by linarith) (by rw [hs]; linarith)]
  refine chord_gen (T := T) (I := j) (pl_nonneg j) (fun i a b => P.l j hj i ?_ ?_) (fun x a b => ?_)
  · have := lt_of_cells (i := 167) (k := i + 1) (by push_cast; linarith); omega
  · have := lt_of_cells (i := i) (k := 193) (by push_cast; linarith); omega
  · rw [mem_ofPred_eq, pos_eq]
    exact mem_row D h1 h2 (by linarith) (by linarith)

/-- the line near the top edge, if it lies above the leftmost corner -/
theorem hori_up (P : Per T) (D : Dir τ d) {j : ℕ} (hj : j ≤ 12) (x0 : 167 * 4194304 ≤ x2 - τ * d) (x1 : x2 - τ * d ≤ 181 * 4194304) {m : ℝ}
    (h1 : y2 + d + τ * m = (12 * j + 24) * 4194304) (h0 : 0 ≤ m) (h2 : τ * (τ * m) ≤ ell τ - 12 * 4194304) :
    Stp T.s (T.pl j) (x2 - τ * d + 12 * 4194304) - Stp T.s (T.pl j) (x2 - τ * d + m) ≤ T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) j := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0; have hl := ell_pos τ; have hd := D.hd
  have hp : 0 < 1 + τ ^ 2 := by positivity
  have hm := mul_nonneg t0.le h0
  refine chord_gen (T := T) (I := j) (pl_nonneg j) (fun i a b => P.l j hj i ?_ ?_) (fun x a b => ?_)
  · have := lt_of_cells (i := 167) (k := i + 1) (by push_cast; linarith); omega
  · have := lt_of_cells (i := i) (k := 193) (by push_cast; linarith); omega
  · rw [mem_ofPred_eq, pos_eq, ← h1, mem_tilt]
    have k1 : x ≤ x2 - τ * (y2 + d + τ * m - y2) + ell τ := by nlinarith
    refine ⟨⟨by nlinarith [mul_nonneg t0.le hm], k1⟩, ?_, ?_⟩
    · rw [hd] at k1
      nlinarith [mul_nonneg t0.le (sub_nonneg.2 k1), mul_nonneg hp.le (by linarith : 0 ≤ d + τ * m - τ * d)]
    · rw [hd]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 a)]

/-- the line near the bottom edge, if it lies above the lowest corner -/
theorem hori_low (P : Per T) (D : Dir τ d) {j : ℕ} (hj : j ≤ 12) (x0 : 167 * 4194304 ≤ x2) (x1 : x2 ≤ 181 * 4194304) {m : ℝ}
    (h1 : y2 + τ * m = (12 * j + 24) * 4194304) (_ : 0 ≤ m) (h2 : m ≤ d) :
    Stp T.s (T.pl j) (x2 + m) - Stp T.s (T.pl j) x2 ≤ T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) j := by
  have t0 := D.t0; have d12 := D.d12
  refine chord_gen (T := T) (I := j) (pl_nonneg j) (fun i a b => P.l j hj i ?_ ?_) (fun x a b => ?_)
  · have := lt_of_cells (i := 167) (k := i + 1) (by push_cast; linarith); omega
  · have := lt_of_cells (i := i) (k := 193) (by push_cast; linarith); omega
  · rw [mem_ofPred_eq, pos_eq]
    exact mem_bot D a (by linarith) (by rw [← h1]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 b)]) (by rw [← h1]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)])
end SqCover
