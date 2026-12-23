import SqCover.AreaSound
/-! The measure of a set, and the theorem that a box that passes the test contains only squares of measure at least 1. -/
namespace SqCover
open MeasureTheory Set

/-- density on line `I` -/
noncomputable def Tab.lnd (T : Tab) (I : ℕ) (y : ℝ) : ℝ := stp T.s (fun k => (at' T.ld T.s I k : ℝ)) y
/-- cumulative mass on line `I` -/
noncomputable def Tab.Φ (T : Tab) (I : ℕ) (y : ℝ) : ℝ := Stp T.s (fun k => (at' T.ld T.s I k : ℝ)) y
/-- position of the lines `x = 12 I`, `y = 12 I` -/
def pos (I : ℕ) : ℝ := ((ci I * U : ℕ) : ℝ)

/-- mass on the vertical line `I` inside `Q` -/
noncomputable def Tab.vert (T : Tab) (Q : Set (ℝ × ℝ)) (I : ℕ) : ℝ := ∫ y in {y | (pos I, y) ∈ Q}, T.lnd I y
/-- mass on the horizontal line `I` inside `Q` -/
noncomputable def Tab.hori (T : Tab) (Q : Set (ℝ × ℝ)) (I : ℕ) : ℝ := ∫ x in {x | (x, pos I) ∈ Q}, T.lnd I x

/-- the measure of a set; a unit square has to get at least `144 sc U²` -/
noncomputable def Tab.mass (T : Tab) (Q : Set (ℝ × ℝ)) : ℝ :=
  (∫ q in Q, gd T.s T.dens q.1 q.2) + 4194304 * ∑ I ∈ Finset.range T.K, T.vert Q I + 4194304 * ∑ I ∈ Finset.range T.K, T.hori Q I

variable {T : Tab}

theorem lnd_nonneg (I : ℕ) (y : ℝ) : 0 ≤ T.lnd I y := stp_nonneg (fun _ => Nat.cast_nonneg _) y
theorem integrable_lnd (I : ℕ) : Integrable (T.lnd I) := integrable_stp _ _
theorem vert_nonneg (Q : Set (ℝ × ℝ)) (I : ℕ) : 0 ≤ T.vert Q I := integral_nonneg fun _ => lnd_nonneg _ _
theorem hori_nonneg (Q : Set (ℝ × ℝ)) (I : ℕ) : 0 ≤ T.hori Q I := integral_nonneg fun _ => lnd_nonneg _ _

theorem pwl_Φ (h : TabOK T) {I : ℕ} (hI : I < T.K) : Pwl T.s (at' T.ld T.s I) (at' T.lz T.s I) (T.Φ I) := pwl_Stp (partial_sums (h.l0 I hI) (h.l1 I hI))

/-- the mass of a chord -/
theorem chord_le {I : ℕ} {lo hi : ℝ} {S : Set ℝ} (h : ∀ y, lo ≤ y → y ≤ hi → y ∈ S) : max 0 (T.Φ I hi - T.Φ I lo) ≤ ∫ y in S, T.lnd I y := by
  apply max_le (integral_nonneg fun _ => lnd_nonneg _ _)
  rcases le_total lo hi with hle | hle
  · rw [show T.Φ I hi - T.Φ I lo = ∫ y in lo..hi, T.lnd I y from Stp_sub _ _ _ _, intervalIntegral.integral_of_le hle]
    exact setIntegral_mono_set (integrable_lnd I).integrableOn (Filter.Eventually.of_forall fun _ => lnd_nonneg _ _)
      (Filter.Eventually.of_forall fun y hy => h y hy.1.le hy.2)
  · have : T.Φ I hi ≤ T.Φ I lo := Stp_mono (fun _ => Nat.cast_nonneg _) hle
    exact (by linarith : T.Φ I hi - T.Φ I lo ≤ 0).trans (integral_nonneg fun _ => lnd_nonneg _ _)

theorem measurable_vsec {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) (x : ℝ) : MeasurableSet {y | (x, y) ∈ Q} := hQ.preimage (by fun_prop)
theorem measurable_hsec {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) (y : ℝ) : MeasurableSet {x | (x, y) ∈ Q} := hQ.preimage (by fun_prop)

/-- the two terms of neighbouring lines -/
theorem two_terms {K J : ℕ} {f : ℕ → ℝ} (hf : ∀ I, 0 ≤ f I) :
    (if J = 0 ∨ K ≤ J then 0 else f J) + (if J + 1 = 0 ∨ K ≤ J + 1 then 0 else f (J + 1)) ≤ ∑ I ∈ Finset.range K, f I := by
  by_cases h1 : J + 1 < K
  · have h2 : ∑ I ∈ ({J, J + 1} : Finset ℕ), f I ≤ ∑ I ∈ Finset.range K, f I := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [Finset.mem_range]; omega
    rw [Finset.sum_pair (by omega)] at h2
    have := hf J; have := hf (J + 1)
    split_ifs <;> linarith
  · have h0 : (if J + 1 = 0 ∨ K ≤ J + 1 then 0 else f (J + 1)) = 0 := by simp only [show K ≤ J + 1 by omega, or_true, ite_true]
    rw [h0, add_zero]
    split_ifs with h
    · exact Finset.sum_nonneg fun i _ => hf i
    · push Not at h
      exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.2 h.2)
theorem one_term {K J : ℕ} {f : ℕ → ℝ} (hf : ∀ I, 0 ≤ f I) : (if J = 0 ∨ K ≤ J then 0 else f J) ≤ ∑ I ∈ Finset.range K, f I := by
  split_ifs with h
  · exact Finset.sum_nonneg fun i _ => hf i
  · push Not at h
    exact Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.2 h.2)

theorem ite_mul_le {P : Prop} [Decidable P] {k x y : ℝ} (hk : 0 ≤ k) (h : x ≤ y) : (if P then 0 else k * x) ≤ k * (if P then 0 else y) := by
  split_ifs
  · simp
  · exact mul_le_mul_of_nonneg_left h hk

/-- the vertical part of `lines` -/
theorem linesV_sound (h : TabOK T) {C : Chart} {B : Box} {G : Geo} {c c' : Coef} {p : Pos} {s : ℝ} (hB : B.At p s) (hC : C.Valid p)
    (hl : mix s G.l0 G.l1 ≤ ell p.s) (hm : mix s G.m0 G.m1 ≤ ust p.s)
    (e : (if C.tx then (addLine T C B G true true C.J .cross (.edge true) c).bind (addLine T C B G true true (C.J + 1) (.edge false) .crossU)
      else addLine T C B G true false C.J (.edge false) (.edge true) c) = some c') :
    c'.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) ≤ c.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1)
      + 2 * 4194304 * 16777216 * ∑ I ∈ Finset.range T.K, T.vert (C.sq p) I := by
  have eX : pos C.J = C.X := rfl
  have eX' : pos (C.J + 1) = C.X + 12 * 4194304 := X_succ C
  have eX1 : ((ci C.J * U : ℕ) : ℝ) = C.X := rfl
  cases ht : C.tx with
  | true =>
    simp only [ht, ite_true, Option.bind_eq_some_iff] at e
    obtain ⟨c1, e1, e2⟩ := e
    have s1 := addLine_sound (fun I hI => pwl_Φ h hI) hB e1
    have s2 := addLine_sound (fun I hI => pwl_Φ h hI) hB e2
    have k1 := ite_mul_le (P := C.J = 0 ∨ T.K ≤ C.J) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J)
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true C.J .cross) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true C.J (.edge true))
      (S := {y | (pos C.J, y) ∈ C.sq p}) (fun y h0 h1 => by
        simp only [epos, vpos, ite_true, eX1] at h0 h1
        exact chord_x1 hC ht h0 (by linarith)))
    have k2 := ite_mul_le (P := C.J + 1 = 0 ∨ T.K ≤ C.J + 1) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J + 1)
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true (C.J + 1) (.edge false)) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true (C.J + 1) .crossU)
      (S := {y | (pos (C.J + 1), y) ∈ C.sq p}) (fun y h0 h1 => by
        simp only [epos, vpos, ite_true, Bool.false_eq_true, ite_false, X_succ] at h0 h1
        show (pos (C.J + 1), y) ∈ C.sq p
        rw [eX']
        exact chord_x2 hC ht (by linarith) (by linarith)))
    have := mul_le_mul_of_nonneg_left (two_terms (K := T.K) (J := C.J) (f := T.vert (C.sq p)) (vert_nonneg _)) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216)
    rw [mul_add] at this
    unfold Tab.vert at this ⊢
    linarith
  | false =>
    simp only [ht, Bool.false_eq_true, ite_false] at e
    have s1 := addLine_sound (fun I hI => pwl_Φ h hI) hB e
    have k1 := ite_mul_le (P := C.J = 0 ∨ T.K ≤ C.J) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J)
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true C.J (.edge false)) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) true C.J (.edge true))
      (S := {y | (pos C.J, y) ∈ C.sq p}) (fun y h0 h1 => by
        simp only [epos, vpos, ite_true, Bool.false_eq_true, ite_false, eX1] at h0 h1
        exact chord_x3 hC ht (by linarith) (by linarith)))
    have := mul_le_mul_of_nonneg_left (one_term (K := T.K) (J := C.J) (f := T.vert (C.sq p)) (vert_nonneg _)) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216)
    unfold Tab.vert at this ⊢
    linarith

/-- the horizontal part of `lines` -/
theorem linesH_sound (h : TabOK T) {C : Chart} {B : Box} {G : Geo} {c c' : Coef} {p : Pos} {s : ℝ} (hB : B.At p s) (hC : C.Valid p)
    (hl : mix s G.l0 G.l1 ≤ ell p.s) (hm : mix s G.m0 G.m1 ≤ ust p.s)
    (e : (if C.ty then (addLine T C B G false true C.J' (.edge false) .cross c).bind (addLine T C B G false true (C.J' + 1) .crossU (.edge true))
      else addLine T C B G false false C.J' (.edge false) (.edge true) c) = some c') :
    c'.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) ≤ c.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1)
      + 2 * 4194304 * 16777216 * ∑ I ∈ Finset.range T.K, T.hori (C.sq p) I := by
  have eY' : pos (C.J' + 1) = C.Y + 12 * 4194304 := Y_succ C
  have eY1 : ((ci C.J' * U : ℕ) : ℝ) = C.Y := rfl
  cases ht : C.ty with
  | true =>
    simp only [ht, ite_true, Option.bind_eq_some_iff] at e
    obtain ⟨c1, e1, e2⟩ := e
    have s1 := addLine_sound (fun I hI => pwl_Φ h hI) hB e1
    have s2 := addLine_sound (fun I hI => pwl_Φ h hI) hB e2
    have k1 := ite_mul_le (P := C.J' = 0 ∨ T.K ≤ C.J') (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J')
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false C.J' (.edge false)) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false C.J' .cross)
      (S := {x | (x, pos C.J') ∈ C.sq p}) (fun x h0 h1 => by
        simp only [epos, hpos, Bool.false_eq_true, ite_false, eY1] at h0 h1
        exact chord_y1 hC ht (by linarith) h1))
    have k2 := ite_mul_le (P := C.J' + 1 = 0 ∨ T.K ≤ C.J' + 1) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J' + 1)
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false (C.J' + 1) .crossU) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false (C.J' + 1) (.edge true))
      (S := {x | (x, pos (C.J' + 1)) ∈ C.sq p}) (fun x h0 h1 => by
        simp only [epos, hpos, ite_true, Bool.false_eq_true, ite_false, Y_succ] at h0 h1
        show (x, pos (C.J' + 1)) ∈ C.sq p
        rw [eY']
        exact chord_y2 hC ht (by linarith) (by linarith)))
    have := mul_le_mul_of_nonneg_left (two_terms (K := T.K) (J := C.J') (f := T.hori (C.sq p)) (hori_nonneg _)) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216)
    rw [mul_add] at this
    unfold Tab.hori at this ⊢
    linarith
  | false =>
    simp only [ht, Bool.false_eq_true, ite_false] at e
    have s1 := addLine_sound (fun I hI => pwl_Φ h hI) hB e
    have k1 := ite_mul_le (P := C.J' = 0 ∨ T.K ≤ C.J') (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216) (chord_le (T := T) (I := C.J')
      (lo := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false C.J' (.edge false)) (hi := epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) false C.J' (.edge true))
      (S := {x | (x, pos C.J') ∈ C.sq p}) (fun x h0 h1 => by
        simp only [epos, hpos, ite_true, Bool.false_eq_true, ite_false, eY1] at h0 h1
        exact chord_y3 hC ht (by linarith) (by linarith)))
    have := mul_le_mul_of_nonneg_left (one_term (K := T.K) (J := C.J') (f := T.hori (C.sq p)) (hori_nonneg _)) (by norm_num : (0:ℝ) ≤ 2 * 4194304 * 16777216)
    unfold Tab.hori at this ⊢
    linarith

/-- a box that passes the final test -/
theorem bound_sound (h : TabOK T) {C : Chart} {B : Box} {c : Coef} {p : Pos} (e : coef T C B (geo C B) = some c) (hf : final C B (geo C B) c = true)
    (hB : B.Has p) (hC : C.Valid p) : 144 * T.sc * 4194304 ^ 2 ≤ T.mass (C.sq p) := by
  obtain ⟨s, s0, s1, hs⟩ := exists_mix hB.t0 hB.t1
  have hA : B.At p s := ⟨hB, s0, s1, hs⟩
  have htt : B.t0 ≤ B.t1 := by exact_mod_cast hB.t0.trans hB.t1
  have hl : mix s (geo C B).l0 (geo C B).l1 ≤ ell p.s := by
    have := lam_mix_le B.t0 B.t1 ((B.t0 + B.t1) / 2) s0 s1
    rw [← hs] at this; exact this
  have hm : mix s (geo C B).m0 (geo C B).m1 ≤ ust p.s := by
    have := mu_mix_le htt s0 s1
    rw [← hs] at this; exact this
  generalize geo C B = G at *
  unfold coef at e
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  obtain ⟨c2, ⟨c3, ⟨c1, e1, e4⟩, e5⟩, e3⟩ := e
  have f1 := final_sound hf hB s0 s1 hs
  rw [← e3] at f1
  have f2 := (wallY_sound (B := B) (G := G) (c := wallX C B G c2) (l := mix s G.l0 G.l1) (m := mix s G.m0 G.m1) hC)
  have f3 := (wallX_sound (B := B) (G := G) (c := c2) (m := mix s G.m0 G.m1) hC hl)
  have f4 := linesH_sound h hA hC hl hm e5
  have f5 := linesV_sound h hA hC hl hm e4
  have f6 := areaCoef_sound h (m := mix s G.m0 G.m1) e1 hA hC.s0 hC.s1
  have f7 : ∫ q in sq (C.α p) (C.β p) p.s (mix s G.l0 G.l1), gd T.s T.dens q.1 q.2 ≤ ∫ q in C.sq p, gd T.s T.dens q.1 q.2 := by
    apply setIntegral_mono_set (integrable_gd _ _).integrableOn (Filter.Eventually.of_forall fun q => gd_nonneg T.dens_nonneg _ _)
    exact Filter.Eventually.of_forall fun q hq => ⟨hq.1, by linarith [hq.2.1], hq.2.2.1, by linarith [hq.2.2.2]⟩
  unfold Tab.mass
  linarith
end SqCover
