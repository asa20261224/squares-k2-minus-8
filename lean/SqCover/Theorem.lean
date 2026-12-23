import SqCover.Lower
/-! The main theorem for one table: if all tests succeed, `n` unit squares do not fit in a square of side less than `K`. -/
namespace SqCover
open MeasureTheory Set

theorem tabOK_sound {T : Tab} (h : tabOK T = true) (h' : linOK T = true) : TabOK T ∧ TabSym T := by
  simp only [tabOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [linOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hs, l0⟩, hl⟩ := h'
  refine ⟨⟨fun i hi k hk => ((h i hi).2 k hk).1.1.1, fun i hi => (h i hi).1.1.1.1.1, fun i hi k hk => ?_, fun i hi => (h i hi).1.1.1.1.2, fun i hi k hk => ?_,
    fun i hi => (h i hi).1.1.1.2, fun i hi k hk => ?_, fun i hi => (h i hi).1.1.2, fun i hi k hk => ?_, fun i hi => (h i hi).1.2, fun i hi k hk => ?_, ?_,
    fun I hI => (hl I hI).1, fun I hI k hk => ?_⟩, ⟨hs, fun i hi k hk => ((h i hi).2 k hk).1.1.1, ?_, l0, fun I hI hI0 k hk => ?_, fun I hI k hk => ((hl I hI).2 k hk).1.2⟩⟩
  · rcases ((h i hi).2 k (by omega)).2 with g | g
    · omega
    · exact g.1.1.1.1
  · rcases ((h i hi).2 k (by omega)).2 with g | g
    · omega
    · exact g.1.1.1.2
  · rcases ((h i hi).2 k (by omega)).2 with g | g
    · omega
    · exact g.1.1.2
  · rcases ((h i hi).2 k (by omega)).2 with g | g
    · omega
    · exact g.1.2
  · rcases ((h i hi).2 k (by omega)).2 with g | g
    · omega
    · exact g.2
  · intro i hi k hk i' hi' k' hk' a b c d
    have g := ((h i hi).2 k hk).1.2 (i' + 1 - i) (by omega) (k' + 1 - k) (by omega)
    rw [show i + (i' + 1 - i) - 1 = i' by omega, show k + (k' + 1 - k) - 1 = k' by omega] at g
    rcases g with (g | g) | g
    · exact g
    · omega
    · omega
  · rcases ((hl I hI).2 k (by omega)).2 with g | g
    · omega
    · exact g
  · exact fun i hi k hk => ((h i hi).2 k hk).1.1.2
  · rcases ((hl I hI).2 k hk).1.1 with g | g
    · omega
    · exact g

variable {T : Tab}

theorem list_sum_cast (K : ℕ) (f : ℕ → ℕ) : ((((List.range K).map f).sum : ℕ) : ℝ) = ∑ I ∈ Finset.range K, (f I : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]; simp

theorem mass_inner (h : TabOK T) (hs : T.s = 12 * T.K + 48) {n : ℕ} (hm : massOK T n = true) : T.mass (inner T.K) < n * (144 * T.sc * 4194304 ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 24 * 4194304 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (12 * T.K + 24) * 4194304 := ⟨_, rfl⟩
  have hab : a ≤ b := by omega
  have hbs : b < T.s * 4194304 := by omega
  have has : a < T.s * 4194304 := by omega
  have ha' : (a:ℝ) = 24 * 4194304 := by rw [ha]; push_cast; ring
  have hb' : (b:ℝ) = (12 * T.K + 24) * 4194304 := by rw [hb]; push_cast; ring
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hin : inner T.K = Ioo (a:ℝ) b ×ˢ Ioo (a:ℝ) b := by unfold inner; rw [ha', hb']
  -- area
  have e1 : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ (MM T.s T.dens b b - MM T.s T.dens b a) - (MM T.s T.dens a b - MM T.s T.dens a a) := by
    obtain ⟨i1, i2⟩ := strip_v (n := T.s) (g := T.dens) (u := fun _ => (a:ℝ)) (v := fun _ => (b:ℝ)) measurable_const measurable_const hab'
    have hm : MeasurableSet (inner T.K) := by rw [hin]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ ∫ q : ℝ × ℝ, (if (a:ℝ) < q.2 ∧ q.2 ≤ b then sg a b q.1 else 0) * gd T.s T.dens q.1 q.2 := by
      rw [← integral_indicator hm]
      apply integral_mono ((integrable_gd _ _).indicator hm) i1
      intro q
      have g0 := gd_nonneg (n := T.s) T.dens_nonneg q.1 q.2
      have sg1 : ∀ x : ℝ, sg a b x = if (a:ℝ) < x ∧ x ≤ b then 1 else 0 := by
        intro x; unfold sg
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : (b:ℝ) < x ∧ x ≤ a => by linarith [h.1, h.2])), sub_zero]
      simp only [sg1]
      by_cases hq : q ∈ inner T.K
      · rw [indicator_of_mem hq]
        rw [hin] at hq
        simp only [hq.1.1, hq.1.2.le, hq.2.1, hq.2.2.le, and_self, ite_true, one_mul]; exact le_rfl
      · rw [indicator_of_notMem hq]
        split_ifs <;> simp [g0]
    refine this.trans (le_of_eq ?_)
    rw [i2]
    simp only [GG_sub]
    rw [intervalIntegral.integral_sub (ii_GG measurable_const _ _) (ii_GG measurable_const _ _), MM_sub, MM_sub]
  -- lines
  have line : ∀ (I : ℕ) (S : Set ℝ), S ⊆ Ioo (a:ℝ) b → ∫ y in S, T.lnd I y ≤ T.Φ I b - T.Φ I a := by
    intro I S hS
    rw [show T.Φ I b - T.Φ I a = ∫ y in (a:ℝ)..b, T.lnd I y from Stp_sub _ _ _ _, intervalIntegral.integral_of_le hab']
    exact setIntegral_mono_set (integrable_lnd I).integrableOn (Filter.Eventually.of_forall fun _ => lnd_nonneg _ _)
      (Filter.Eventually.of_forall fun y hy => Ioo_subset_Ioc_self (hS hy))
  have e2 : ∑ I ∈ Finset.range T.K, T.vert (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, (T.Φ I b - T.Φ I a) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.2)
  have e3 : ∑ I ∈ Finset.range T.K, T.hori (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, (T.Φ I b - T.Φ I a) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.1)
  rw [Finset.sum_sub_distrib] at e2 e3
  have hlin : ∀ v < T.s * 4194304, ((((List.range T.K).map fun I => lAt T I v).sum : ℕ) : ℝ) = ∑ I ∈ Finset.range T.K, T.Φ I v := by
    intro v hv
    rw [list_sum_cast]
    exact Finset.sum_congr rfl fun I hI => ((pwl_Φ h (Finset.mem_range.1 hI)).nat (div_facts hv).1).symm
  simp only [massOK, decide_eq_true_eq] at hm
  have hm' := Nat.cast_lt (α := ℝ).2 hm
  rw [show (24 * U : ℕ) = a from ha.symm, show ((12 * T.K + 24) * U : ℕ) = b from hb.symm] at hm'
  push_cast at hm'
  rw [m2_eq h hbs hbs, m2_eq h has has, m2_eq h hbs has, m2_eq h has hbs] at hm'
  have h1 := hlin b hbs; have h2 := hlin a has
  push_cast at h1 h2
  rw [h1, h2] at hm'
  unfold Tab.mass
  linarith

/-- If all tests of a table succeed, then `n` unit squares fit only in squares of side at least `K`. -/
theorem lower_bound {n m : ℕ} (h1 : tabOK T = true) (h2 : linOK T = true) (h3 : massOK T n = true) (h4 : ∀ J < T.K / 2 + 1, checkRow T noSkip m J = true)
    {L : ℝ} (hL : Packs n L) : (T.K : ℝ) ≤ L := by
  obtain ⟨h, hy⟩ := tabOK_sound h1 h2
  refine packing_bound hy (quarter h (n := m) (fun J J' hJ hJ' => ?_)) (mass_inner h hy.s h3) hL
  have := h4 J (by omega)
  simp only [checkRow, List.all_eq_true, List.mem_range] at this
  exact this J' (by omega)

/-- the smallest square for `K² - r` unit squares has side `K` -/
theorem isLeast_of_tests {n m : ℕ} (h0 : n ≤ T.K ^ 2) (h1 : tabOK T = true) (h2 : linOK T = true) (h3 : massOK T n = true)
    (h4 : ∀ J < T.K / 2 + 1, checkRow T noSkip m J = true) : IsLeast {L : ℝ | Packs n L} T.K :=
  ⟨packs_grid h0, fun _ hL => lower_bound h1 h2 h3 h4 hL⟩
end SqCover
