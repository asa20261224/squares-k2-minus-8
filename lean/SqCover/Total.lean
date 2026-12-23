import SqCover.Large
/-! The total mass of the pattern in the container of side `K ≥ 26` is less than `K² - 8`. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

/-- the mass of the container as a sum over the cells -/
theorem mass_inner_le {T : Tab} (hs : T.s = 12 * T.K + 48) :
    T.mass (inner T.K) ≤ 4194304 ^ 2 * (∑ a ∈ Finset.range (12 * T.K), ∑ b ∈ Finset.range (12 * T.K), T.dens (24 + a) (24 + b)
      + 2 * ∑ I ∈ Finset.range T.K, ∑ b ∈ Finset.range (12 * T.K), (at' T.ld T.s I (24 + b) : ℝ)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((24 : ℕ) : ℝ) * 4194304 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((24 + 12 * T.K : ℕ) : ℝ) * 4194304 := ⟨_, rfl⟩
  have hab : a ≤ b := by rw [ha, hb]; push_cast; have : (0:ℝ) ≤ T.K := Nat.cast_nonneg _; linarith
  have hin : inner T.K = Ioo a b ×ˢ Ioo a b := by unfold inner; rw [ha, hb]; push_cast; congr 1 <;> congr 1 <;> ring
  -- area
  have e1 : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ (MM T.s T.dens b b - MM T.s T.dens b a) - (MM T.s T.dens a b - MM T.s T.dens a a) := by
    obtain ⟨i1, i2⟩ := strip_v (n := T.s) (g := T.dens) (u := fun _ => a) (v := fun _ => b) measurable_const measurable_const hab
    have hm : MeasurableSet (inner T.K) := by rw [hin]; exact measurableSet_Ioo.prod measurableSet_Ioo
    have : ∫ q in inner T.K, gd T.s T.dens q.1 q.2 ≤ ∫ q : ℝ × ℝ, (if a < q.2 ∧ q.2 ≤ b then sg a b q.1 else 0) * gd T.s T.dens q.1 q.2 := by
      rw [← integral_indicator hm]
      apply integral_mono ((integrable_gd _ _).indicator hm) i1
      intro q
      have g0 := gd_nonneg (n := T.s) T.dens_nonneg q.1 q.2
      have sg1 : ∀ x : ℝ, sg a b x = if a < x ∧ x ≤ b then 1 else 0 := by
        intro x; unfold sg
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : b < x ∧ x ≤ a => by linarith [h.1, h.2])), sub_zero]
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
  have grid : ∀ p q : ℕ, p ≤ T.s → q ≤ T.s → MM T.s T.dens ((p : ℝ) * 4194304) ((q : ℝ) * 4194304) = 4194304 ^ 2 * ∑ i ∈ Finset.range p, ∑ k ∈ Finset.range q, T.dens i k := by
    intro p q hp hq
    have e : ∀ y, GG T.s T.dens ((p : ℝ) * 4194304) y = ∑ i ∈ Finset.range p, 4194304 * stp T.s (T.dens i) y := by
      intro y
      change Stp T.s (fun i => stp T.s (T.dens i) y) _ = _
      rw [Stp_grid _ _ p hp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    unfold MM
    simp only [e]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (intervalIntegrable_stp _ _ _ _).const_mul _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    change 4194304 * Stp T.s (T.dens i) _ = _
    rw [Stp_grid _ _ q hq]; ring
  have e1' : (MM T.s T.dens b b - MM T.s T.dens b a) - (MM T.s T.dens a b - MM T.s T.dens a a) =
      4194304 ^ 2 * ∑ x ∈ Finset.range (12 * T.K), ∑ y ∈ Finset.range (12 * T.K), T.dens (24 + x) (24 + y) := by
    rw [ha, hb, grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega), grid _ _ (by omega) (by omega)]
    simp only [Finset.sum_range_add _ 24 (12 * T.K), Finset.sum_add_distrib]
    ring
  -- lines
  have line : ∀ (I : ℕ) (S : Set ℝ), S ⊆ Ioo a b → ∫ y in S, T.lnd I y ≤ 4194304 * ∑ k ∈ Finset.range (12 * T.K), (at' T.ld T.s I (24 + k) : ℝ) := by
    intro I S hS
    have h1 : Stp T.s (fun k => (at' T.ld T.s I k : ℝ)) b - Stp T.s (fun k => (at' T.ld T.s I k : ℝ)) a = 4194304 * ∑ k ∈ Finset.range (12 * T.K), (at' T.ld T.s I (24 + k) : ℝ) := by
      rw [ha, hb, Stp_grid _ _ _ (by omega), Stp_grid _ _ _ (by omega), Finset.sum_range_add]; ring
    rw [← h1, Stp_sub, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set (integrable_lnd I).integrableOn (Filter.Eventually.of_forall fun _ => lnd_nonneg _ _)
      (Filter.Eventually.of_forall fun y hy => Ioo_subset_Ioc_self (hS hy))
  have e2 : ∑ I ∈ Finset.range T.K, T.vert (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, 4194304 * ∑ k ∈ Finset.range (12 * T.K), (at' T.ld T.s I (24 + k) : ℝ) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.2)
  have e3 : ∑ I ∈ Finset.range T.K, T.hori (inner T.K) I ≤ ∑ I ∈ Finset.range T.K, 4194304 * ∑ k ∈ Finset.range (12 * T.K), (at' T.ld T.s I (24 + k) : ℝ) :=
    Finset.sum_le_sum fun I _ => line I _ (fun y hy => by rw [hin] at hy; exact hy.1)
  rw [← Finset.mul_sum] at e2 e3
  unfold Tab.mass
  rw [e1'] at e1
  linarith

/-- a sum over all cells of a row -/
theorem sum_phi {F : ℕ → ℕ} (hF : ∀ u < 12, F (168 + (11 - u)) = F (168 + u)) (x : ℕ) :
    ∑ a ∈ Finset.range (12 * (24 + x)), F (phi (24 + x) (24 + a)) = 2 * ∑ p ∈ Finset.range 144, F (24 + p) + x * ∑ u ∈ Finset.range 12, F (168 + u) := by
  rw [show 12 * (24 + x) = 144 + (12 * x + 144) by ring, Finset.sum_range_add, Finset.sum_range_add]
  have p1 : ∑ a ∈ Finset.range 144, F (phi (24 + x) (24 + a)) = ∑ p ∈ Finset.range 144, F (24 + p) := by
    apply Finset.sum_congr rfl; intro a ha; have ha := Finset.mem_range.1 ha
    refine congrArg F ?_
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega
  have p3 : ∑ r ∈ Finset.range 144, F (phi (24 + x) (24 + (144 + (12 * x + r)))) = ∑ p ∈ Finset.range 144, F (24 + p) := by
    rw [← Finset.sum_range_reflect (fun p => F (24 + p))]
    apply Finset.sum_congr rfl; intro r hr; have hr := Finset.mem_range.1 hr
    refine congrArg F ?_
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega
  have p2 : ∑ b ∈ Finset.range (12 * x), F (phi (24 + x) (24 + (144 + b))) = ∑ b ∈ Finset.range (12 * x), F (168 + b % 12) := by
    apply Finset.sum_congr rfl; intro b hb; have hb := Finset.mem_range.1 hb
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rcases le_total (24 + (144 + b) - 24) (12 * (24 + x) + 23 - (24 + (144 + b))) with h | h
    · rw [min_eq_left h]; exact congrArg F (by omega)
    · rw [min_eq_right h, ← hF _ (Nat.mod_lt _ (by norm_num))]; exact congrArg F (by omega)
  have p4 : ∀ x : ℕ, ∑ b ∈ Finset.range (12 * x), F (168 + b % 12) = x * ∑ u ∈ Finset.range 12, F (168 + u) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      have e : ∑ u ∈ Finset.range 12, F (168 + (12 * x + u) % 12) = ∑ u ∈ Finset.range 12, F (168 + u) := by
        apply Finset.sum_congr rfl; intro u hu; have hu := Finset.mem_range.1 hu
        rw [show (12 * x + u) % 12 = u by omega]
      rw [show 12 * (x + 1) = 12 * x + 12 by ring, Finset.sum_range_add, ih, e]; ring
  rw [p1, p2, p3, p4]; ring

/-- a sum over all lines -/
theorem sum_psi (H : ℕ → ℕ) (x : ℕ) :
    ∑ I ∈ Finset.range (24 + x), (if I = 0 then 0 else H (psi (24 + x) I)) = 2 * ∑ J ∈ Finset.range 11, H (J + 1) + (x + 1) * H 12 := by
  rw [show 24 + x = 12 + ((x + 1) + 11) by ring, Finset.sum_range_add, Finset.sum_range_add]
  have p1 : ∑ I ∈ Finset.range 12, (if I = 0 then 0 else H (psi (12 + ((x + 1) + 11)) I)) = ∑ J ∈ Finset.range 11, H (J + 1) := by
    rw [Finset.sum_range_succ']
    simp only [ite_true, add_zero]
    apply Finset.sum_congr rfl; intro J hJ; have hJ := Finset.mem_range.1 hJ
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact congrArg H (by unfold psi; omega)
  have p2 : ∑ I ∈ Finset.range (x + 1), (if 12 + I = 0 then 0 else H (psi (12 + ((x + 1) + 11)) (12 + I))) = (x + 1) * H 12 := by
    have : ∀ I ∈ Finset.range (x + 1), (if 12 + I = 0 then 0 else H (psi (12 + ((x + 1) + 11)) (12 + I))) = H 12 := by
      intro I hI; have hI := Finset.mem_range.1 hI
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact congrArg H (by unfold psi; omega)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have p3 : ∑ r ∈ Finset.range 11, (if 12 + ((x + 1) + r) = 0 then 0 else H (psi (12 + ((x + 1) + 11)) (12 + ((x + 1) + r)))) = ∑ J ∈ Finset.range 11, H (J + 1) := by
    rw [← Finset.sum_range_reflect (fun J => H (J + 1))]
    apply Finset.sum_congr rfl; intro r hr; have hr := Finset.mem_range.1 hr
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact congrArg H (by unfold psi; omega)
  rw [p1, p2, p3]; ring

theorem list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

/-- the total mass is less than `K² - 8` -/
theorem totalK (hy : TabSym T) (hT : T.K = 27) (M : Mid T) (h : totOK T = true) {K : ℕ} (hK : 26 ≤ K) :
    (tabK T K).mass (inner K) < ((K ^ 2 - 8 : ℕ) : ℝ) * (144 * T.sc * 4194304 ^ 2) := by
  have hs : T.s = 372 := by rw [hy.s, hT]
  obtain ⟨x, rfl⟩ : ∃ x, K = 24 + x := ⟨K - 24, by omega⟩
  have le := mass_inner_le (T := tabK T (24 + x)) rfl
  change (tabK T (24 + x)).mass (inner (24 + x)) ≤ 4194304 ^ 2 * (∑ a ∈ Finset.range (12 * (24 + x)), ∑ b ∈ Finset.range (12 * (24 + x)), (tabK T (24 + x)).dens (24 + a) (24 + b)
      + 2 * ∑ I ∈ Finset.range (24 + x), ∑ b ∈ Finset.range (12 * (24 + x)), (at' (tabK T (24 + x)).ld (tabK T (24 + x)).s I (24 + b) : ℝ)) at le
  -- the area
  have a1 : ∑ a ∈ Finset.range (12 * (24 + x)), ∑ b ∈ Finset.range (12 * (24 + x)), (tabK T (24 + x)).dens (24 + a) (24 + b) =
      ((∑ a ∈ Finset.range (12 * (24 + x)), ∑ b ∈ Finset.range (12 * (24 + x)), at' T.g T.s (phi (24 + x) (24 + a)) (phi (24 + x) (24 + b)) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb
    have ha := Finset.mem_range.1 ha; have hb := Finset.mem_range.1 hb
    unfold Tab.dens
    rw [g_tabK T (24 + x) (by change _ < 12 * (24 + x) + 48; omega) (by change _ < 12 * (24 + x) + 48; omega)]
  have a2 : ∀ i < 204, ∑ b ∈ Finset.range (12 * (24 + x)), at' T.g T.s i (phi (24 + x) (24 + b))
      = 2 * ∑ q ∈ Finset.range 144, at' T.g T.s i (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.g T.s i (168 + v) := by
    intro i hi
    refine sum_phi (F := fun k => at' T.g T.s i k) (fun u hu => ?_) x
    rw [hy.sym i (by omega) _ (by omega), hy.sym i (by omega) _ (by omega)]
    exact M.F2 u hu i hi
  have a3 : ∑ a ∈ Finset.range (12 * (24 + x)), ∑ b ∈ Finset.range (12 * (24 + x)), at' T.g T.s (phi (24 + x) (24 + a)) (phi (24 + x) (24 + b))
      = 2 * ∑ p ∈ Finset.range 144, (2 * ∑ q ∈ Finset.range 144, at' T.g T.s (24 + p) (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.g T.s (24 + p) (168 + v))
        + x * ∑ u ∈ Finset.range 12, (2 * ∑ q ∈ Finset.range 144, at' T.g T.s (168 + u) (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.g T.s (168 + u) (168 + v)) := by
    rw [Finset.sum_congr rfl fun a _ => a2 _ (by have := phi_lt (24 + x) (24 + a); omega)]
    refine sum_phi (F := fun i => 2 * ∑ q ∈ Finset.range 144, at' T.g T.s i (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.g T.s i (168 + v)) (fun u hu => ?_) x
    rw [Finset.sum_congr rfl fun q hq => M.F2 u hu (24 + q) (by have := Finset.mem_range.1 hq; omega),
      Finset.sum_congr rfl fun v hv => M.F2 u hu (168 + v) (by have := Finset.mem_range.1 hv; omega)]
  -- the lines
  have l1 : ∑ I ∈ Finset.range (24 + x), ∑ b ∈ Finset.range (12 * (24 + x)), (at' (tabK T (24 + x)).ld (tabK T (24 + x)).s I (24 + b) : ℝ) =
      ((∑ I ∈ Finset.range (24 + x), (if I = 0 then 0 else ∑ b ∈ Finset.range (12 * (24 + x)), at' T.ld T.s (psi (24 + x) I) (phi (24 + x) (24 + b))) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro I hI
    have hI := Finset.mem_range.1 hI
    rw [Finset.sum_congr rfl fun b hb => by rw [ld_tabK T (24 + x) hI (by have := Finset.mem_range.1 hb; change _ < 12 * (24 + x) + 48; omega)]]
    split_ifs <;> simp
  have l2 : ∑ I ∈ Finset.range (24 + x), (if I = 0 then 0 else ∑ b ∈ Finset.range (12 * (24 + x)), at' T.ld T.s (psi (24 + x) I) (phi (24 + x) (24 + b)))
      = 2 * ∑ J ∈ Finset.range 11, (2 * ∑ q ∈ Finset.range 144, at' T.ld T.s (J + 1) (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.ld T.s (J + 1) (168 + v))
        + (x + 1) * (2 * ∑ q ∈ Finset.range 144, at' T.ld T.s 12 (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.ld T.s 12 (168 + v)) := by
    have e : ∀ J ≤ 12, ∑ b ∈ Finset.range (12 * (24 + x)), at' T.ld T.s J (phi (24 + x) (24 + b))
        = 2 * ∑ q ∈ Finset.range 144, at' T.ld T.s J (24 + q) + x * ∑ v ∈ Finset.range 12, at' T.ld T.s J (168 + v) := fun J hJ =>
      sum_phi (F := fun k => at' T.ld T.s J k) (fun u hu => M.L2 J hJ u hu) x
    rw [sum_psi (fun J => ∑ b ∈ Finset.range (12 * (24 + x)), at' T.ld T.s J (phi (24 + x) (24 + b))) x]
    rw [e 12 le_rfl, Finset.sum_congr rfl fun J hJ => e (J + 1) (by have := Finset.mem_range.1 hJ; omega)]
  rw [a1, a3, l1, l2] at le
  unfold totOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, list_sum] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at le
  generalize (∑ p ∈ Finset.range 144, ∑ q ∈ Finset.range 144, at' T.g T.s (24 + p) (24 + q)) = Scc at *
  generalize (∑ p ∈ Finset.range 144, ∑ v ∈ Finset.range 12, at' T.g T.s (24 + p) (168 + v)) = Scp at *
  generalize (∑ u ∈ Finset.range 12, ∑ q ∈ Finset.range 144, at' T.g T.s (168 + u) (24 + q)) = Spc at *
  generalize (∑ u ∈ Finset.range 12, ∑ v ∈ Finset.range 12, at' T.g T.s (168 + u) (168 + v)) = Spp at *
  generalize (∑ J ∈ Finset.range 11, ∑ q ∈ Finset.range 144, at' T.ld T.s (J + 1) (24 + q)) = SA at *
  generalize (∑ J ∈ Finset.range 11, ∑ v ∈ Finset.range 12, at' T.ld T.s (J + 1) (168 + v)) = SB at *
  generalize (∑ q ∈ Finset.range 144, at' T.ld T.s 12 (24 + q)) = A12 at *
  generalize (∑ v ∈ Finset.range 12, at' T.ld T.s 12 (168 + v)) = B12 at *
  have hN : (24 + x) ^ 2 - 8 = x ^ 2 + 48 * x + 568 := by
    have : (24 + x) ^ 2 = x ^ 2 + 48 * x + 576 := by ring
    omega
  rw [hN]
  have key : 2 * (2 * Scc + x * Scp) + x * (2 * Spc + x * Spp) + 2 * (2 * (2 * SA + x * SB) + (x + 1) * (2 * A12 + x * B12)) < (x ^ 2 + 48 * x + 568) * (144 * T.sc) := by
    have k1 := Nat.mul_le_mul_left x h1
    have k2 := Nat.mul_le_mul_left (x ^ 2) h2
    nlinarith
  have key' : ((2 * (2 * Scc + x * Scp) + x * (2 * Spc + x * Spp) + 2 * (2 * (2 * SA + x * SB) + (x + 1) * (2 * A12 + x * B12)) : ℕ) : ℝ) < (((x ^ 2 + 48 * x + 568) * (144 * T.sc) : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at le key' ⊢
  nlinarith
end SqCover
