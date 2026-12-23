import SqCover.StripArea
/-! The area of an almost upright square in the periodic part, bounded below by the pattern. -/
namespace SqCover
open MeasureTheory Set

/-- density of the pattern in column `i` and row `k`: the columns of the unit cell at 156, continued with period 12 -/
def Tab.pg (T : Tab) (k i : ℕ) : ℝ := T.dens (180 + i % 12) k
/-- the same for the line `y = 12 j` -/
def Tab.pl (T : Tab) (j i : ℕ) : ℝ := at' T.ld T.s j (180 + i % 12)
/-- mass of one period of row `k` -/
noncomputable def Tab.pr (T : Tab) (k : ℕ) : ℝ := ∑ u ∈ Finset.range 12, T.pg k u
/-- density of the vertical lines -/
def Tab.pv (T : Tab) (k : ℕ) : ℝ := at' T.ld T.s 13 k

/-- the pattern is a lower bound for the table near the bottom wall, and its density drops across the lines `y = 12 j` -/
structure Per (T : Tab) : Prop where
  K : T.K = 27
  s : T.s = 372
  g : ∀ i, 167 ≤ i → i < 194 → ∀ k < 182, T.pg k i ≤ T.dens i k
  l : ∀ j ≤ 12, ∀ i, 167 ≤ i → i < 194 → T.pl j i ≤ at' T.ld T.s j i
  v : ∀ I, 12 ≤ I → I ≤ 14 → ∀ k < 182, T.pv k ≤ at' T.ld T.s I k
  hb : ∀ j ≤ 12, ∀ i, T.pg (12 * j + 24) i ≤ T.pg (12 * j + 23) i
  hv : ∀ j ≤ 12, T.pv (12 * j + 24) ≤ T.pv (12 * j + 23)

variable {T : Tab}

theorem pg_per (k i : ℕ) : T.pg k (i + 12) = T.pg k i := by unfold Tab.pg; rw [Nat.add_mod_right]
theorem pl_per (j i : ℕ) : T.pl j (i + 12) = T.pl j i := by unfold Tab.pl; rw [Nat.add_mod_right]
theorem pg_nonneg (k i : ℕ) : 0 ≤ T.pg k i := T.dens_nonneg _ _
theorem pl_nonneg (j i : ℕ) : 0 ≤ T.pl j i := Nat.cast_nonneg _
theorem pv_nonneg (k : ℕ) : 0 ≤ T.pv k := Nat.cast_nonneg _

/-- comparison of integrals on an interval -/
theorem ii_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x, a < x → x ≤ b → f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg)
    measurableSet_Ioc (fun x hx => h x hx.1 hx.2)

/-- comparison of step functions on an interval -/
theorem stp_int_le {n : ℕ} {a b : ℕ → ℝ} {x y : ℝ} (hxy : x ≤ y) (h : ∀ i : ℕ, x < (i + 1) * 4194304 → (i:ℝ) * 4194304 < y → a i ≤ b i) :
    ∫ t in x..y, stp n a t ≤ ∫ t in x..y, stp n b t := by
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
  apply setIntegral_mono_on (integrable_stp _ _).integrableOn (integrable_stp _ _).integrableOn measurableSet_Ioc
  intro t ht
  unfold stp
  split_ifs with h0
  · have hc := cel_spec h0.1
    exact h _ (ht.1.trans_le hc.2) (hc.1.trans_le ht.2)
  · exact le_rfl

theorem gd_row {n : ℕ} {g : ℕ → ℕ → ℝ} {y : ℝ} (h0 : 0 < y) (h1 : y ≤ n * 4194304) (t : ℝ) : gd n g t y = stp n (fun i => g i (cel y)) t := by
  unfold gd; congr 1; funext i; unfold stp; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, h1⟩)

theorem lt_of_cells {i k : ℕ} (h : (i:ℝ) * 4194304 < k * 4194304) : i < k := by
  have : (i:ℝ) < k := by linarith
  exact_mod_cast this

/-- a full period of a row -/
theorem row_low (P : Per T) {x y : ℝ} (x0 : 167 * 4194304 ≤ x) (x1 : x ≤ 181 * 4194304) (y0 : 0 < y) (y1 : y ≤ 182 * 4194304) :
    4194304 * T.pr (cel y) ≤ ∫ t in x..x + 12 * 4194304, gd T.s T.dens t y := by
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  simp only [gd_row y0 (by rw [hs]; linarith : y ≤ T.s * 4194304)]
  have hk : cel y < 182 := cel_lt y0 (by push_cast; exact y1)
  have e := per_int (a := T.pg (cel y)) (pg_per _) (n := T.s) (x := x) (by linarith) (by rw [hs]; linarith)
  rw [Stp_sub] at e
  unfold Tab.pr
  rw [← e]
  apply stp_int_le (by linarith)
  intro i h1 h2
  exact P.g i (by have := lt_of_cells (i := 167) (k := i + 1) (by push_cast; linarith); omega) (by
    have := lt_of_cells (i := i) (k := 193) (by push_cast; linarith); omega) _ hk

/-- the part of a column near a line `y = 12 j` -/
theorem col_low (P : Per T) {j : ℕ} (hj : j ≤ 12) {x p q : ℝ} (x0 : 167 * 4194304 < x) (x1 : x ≤ 194 * 4194304) (hpq : p ≤ q)
    (hp : (12 * j + 23) * 4194304 ≤ p) (hq : q ≤ (12 * j + 25) * 4194304) :
    (q - p) * stp T.s (T.pg (12 * j + 24)) x ≤ ∫ y in p..q, gd T.s T.dens x y := by
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  have hj' : (j:ℝ) ≤ 12 := by exact_mod_cast hj
  have xs : 0 < x ∧ x ≤ T.s * 4194304 := ⟨by linarith, by rw [hs]; linarith⟩
  have hc := cel_spec xs.1
  have c0 : 167 ≤ cel x := by have := lt_of_cells (i := 167) (k := cel x + 1) (by push_cast; linarith [hc.2]); omega
  have c1 : cel x < 194 := cel_lt xs.1 (by push_cast; exact x1)
  have e : (q - p) * stp T.s (T.pg (12 * j + 24)) x = ∫ _ in p..q, stp T.s (T.pg (12 * j + 24)) x := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [e, intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
  apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (integrable_gd_right x).integrableOn measurableSet_Ioc
  intro y hy
  have jn : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have y0 : 0 < y := by linarith [hy.1]
  have y1 : y ≤ T.s * 4194304 := by rw [hs]; linarith [hy.2]
  rw [gd_row y0 y1]
  unfold stp
  simp only [xs, and_self, ite_true]
  rcases le_or_gt y ((12 * j + 24) * 4194304) with h | h
  · have : cel y = 12 * j + 23 := cel_eq (by push_cast; linarith [hy.1]) (by push_cast; linarith)
    rw [this]
    exact (P.hb j hj _).trans (P.g _ c0 c1 _ (by omega))
  · have : cel y = 12 * j + 24 := cel_eq (by push_cast; linarith) (by push_cast; linarith [hy.2])
    rw [this]
    exact P.g _ c0 c1 _ (by omega)

variable {x2 y2 τ d : ℝ}

theorem dens_symm (h : TabOK T) : ∀ i < T.s, ∀ k < T.s, T.dens i k = T.dens k i := fun i hi k hk => by unfold Tab.dens; rw [h.sym i hi k hk]

/-- the middle rows -/
theorem rows_low (P : Per T) (D : Dir τ d) (x0 : 167 * 4194304 ≤ x2 - τ * d) (x1 : x2 ≤ 181 * 4194304) (y0 : 0 ≤ y2) (y1 : y2 + d ≤ 182 * 4194304) :
    4194304 * (Stp T.s T.pr (y2 + d) - Stp T.s T.pr (y2 + τ * d)) ≤
      ∫ y in y2 + τ * d..y2 + d, ∫ x in x2 - τ * (y - y2)..x2 - τ * (y - y2) + 12 * 4194304, gd T.s T.dens x y := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  have hle : y2 + τ * d ≤ y2 + d := by linarith
  have i1 : IntervalIntegrable (fun y => 4194304 * stp T.s T.pr y) volume (y2 + τ * d) (y2 + d) := (intervalIntegrable_stp _ _ _ _).const_mul _
  have i2 : IntervalIntegrable (fun y => ∫ x in x2 - τ * (y - y2)..x2 - τ * (y - y2) + 12 * 4194304, gd T.s T.dens x y) volume (y2 + τ * d) (y2 + d) := by
    simp only [GG_sub]
    exact (ii_GG (by fun_prop) _ _).sub (ii_GG (by fun_prop) _ _)
  rw [Stp_sub, ← intervalIntegral.integral_const_mul]
  refine ii_le hle i1 i2 (fun y h1 h2 => ?_)
  have yy : 0 < y ∧ y ≤ T.s * 4194304 := ⟨by linarith, by rw [hs]; linarith⟩
  have : stp T.s T.pr y = T.pr (cel y) := by unfold stp; exact ite_eq_left_of_eq_true _ _ (eq_true yy)
  rw [this]
  exact row_low P (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]) (by nlinarith [mul_nonneg t0.le (by linarith : 0 ≤ y - y2)]) yy.1 (by linarith)

/-- the triangle above the bottom edge; the bottom edge lies near the line `y = 12 j` -/
theorem bot_low (h : TabOK T) (P : Per T) (D : Dir τ d) {j : ℕ} (hj : j ≤ 12) (x0 : 167 * 4194304 ≤ x2) (x1 : x2 ≤ 181 * 4194304)
    (y0 : (12 * j + 23) * 4194304 ≤ y2) (y1 : y2 + τ * d ≤ (12 * j + 25) * 4194304) :
    τ * (d * (4194304 * ∑ m ∈ Finset.range 12, T.pg (12 * j + 24) m) - mo T.s (T.pg (12 * j + 24)) x2) ≤
      ∫ x in x2..x2 + d, ∫ y in y2 + τ * (x - x2)..y2 + τ * d, gd T.s T.dens x y := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0; have d12 := D.d12
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  have hd0 : 0 ≤ d := by linarith
  have ii := fun a b => ii_mom T.s (T.pg (12 * j + 24)) (x2 + d) (-1) a b
  -- first the inner integral
  have s1 : ∫ x in x2..x2 + d, τ * ((x2 + d + -1 * x) * stp T.s (T.pg (12 * j + 24)) x) ≤ ∫ x in x2..x2 + d, ∫ y in y2 + τ * (x - x2)..y2 + τ * d, gd T.s T.dens x y := by
    have hle : x2 ≤ x2 + d := by linarith
    have i2 : IntervalIntegrable (fun x => ∫ y in y2 + τ * (x - x2)..y2 + τ * d, gd T.s T.dens x y) volume x2 (x2 + d) := by
      simp only [GG_sub' (dens_symm h)]
      exact (ii_GG (by fun_prop) _ _).sub (ii_GG (by fun_prop) _ _)
    have i1 : IntervalIntegrable (fun x => τ * ((x2 + d + -1 * x) * stp T.s (T.pg (12 * j + 24)) x)) volume x2 (x2 + d) := (ii _ _).const_mul τ
    refine ii_le hle i1 i2 (fun x h1 h2 => ?_)
    have := col_low P hj (x := x) (p := y2 + τ * (x - x2)) (q := y2 + τ * d) (by linarith) (by linarith)
      (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)]) (by nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1.le)]) y1
    calc _ = (y2 + τ * d - (y2 + τ * (x - x2))) * stp T.s (T.pg (12 * j + 24)) x := by ring
      _ ≤ _ := this
  refine le_trans ?_ s1
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ t0.le
  -- extend the range to a full period
  have s2 := intervalIntegral.integral_add_adjacent_intervals (ii x2 (x2 + d)) (ii (x2 + d) (x2 + 12 * 4194304))
  have s3 : ∫ x in x2 + d..x2 + 12 * 4194304, (x2 + d + -1 * x) * stp T.s (T.pg (12 * j + 24)) x ≤ 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_nonpos measurableSet_Ioc
    intro x hx
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (stp_nonneg (pg_nonneg _) _)
  have s4 : ∫ x in x2..x2 + 12 * 4194304, (x2 + d + -1 * x) * stp T.s (T.pg (12 * j + 24)) x
      = d * (4194304 * ∑ m ∈ Finset.range 12, T.pg (12 * j + 24) m) - mo T.s (T.pg (12 * j + 24)) x2 := by
    rw [← per_int (pg_per _) (n := T.s) (x := x2) (by linarith) (by rw [hs]; linarith), Stp_sub, ← intervalIntegral.integral_const_mul]
    unfold mo
    rw [← intervalIntegral.integral_sub ((intervalIntegrable_stp _ _ _ _).const_mul _)
      (by have := ii_mom T.s (T.pg (12 * j + 24)) (-x2) 1 x2 (x2 + 12 * 4194304)
          refine this.congr ?_
          exact fun x _ => by ring)]
    congr 1; funext x; ring
  linarith

/-- the triangle below the top edge; the top edge lies near the line `y = 12 j` -/
theorem top_low (h : TabOK T) (P : Per T) (D : Dir τ d) {j : ℕ} (hj : j ≤ 12) {bm : ℝ} (hbm : ∀ i, T.pg (12 * j + 24) i ≤ bm)
    (x0 : 167 * 4194304 ≤ x2 - τ * d) (x1 : x2 - τ * d ≤ 181 * 4194304)
    (y0 : (12 * j + 23) * 4194304 ≤ y2 + d) (y1 : y2 + d + τ * d ≤ (12 * j + 25) * 4194304) :
    τ * (mo T.s (T.pg (12 * j + 24)) (x2 - τ * d) - 12 * 4194304 * (12 * 4194304 - d) * bm) ≤
      ∫ x in x2 - τ * d..x2 - τ * d + d, ∫ y in y2 + d..y2 + τ * (x - x2) + ell τ, gd T.s T.dens x y := by
  have t0 := D.t0; have ed := D.ed; have e0 := D.e0; have d12 := D.d12; have hd := D.hd
  have hs : ((T.s : ℕ) : ℝ) = 372 := by rw [P.s]; norm_num
  have hd0 : 0 ≤ d := by linarith
  have hbm0 : 0 ≤ bm := (pg_nonneg _ 0).trans (hbm 0)
  obtain ⟨w, hw⟩ : ∃ w, w = x2 - τ * d := ⟨_, rfl⟩
  rw [← hw] at x0 x1 ⊢
  have ii := fun a b => ii_mom T.s (T.pg (12 * j + 24)) (-w) 1 a b
  have s1 : ∫ x in w..w + d, τ * ((-w + 1 * x) * stp T.s (T.pg (12 * j + 24)) x) ≤ ∫ x in w..w + d, ∫ y in y2 + d..y2 + τ * (x - x2) + ell τ, gd T.s T.dens x y := by
    have hle : w ≤ w + d := by linarith
    have i2 : IntervalIntegrable (fun x => ∫ y in y2 + d..y2 + τ * (x - x2) + ell τ, gd T.s T.dens x y) volume w (w + d) := by
      simp only [GG_sub' (dens_symm h)]
      exact (ii_GG (by fun_prop) _ _).sub (ii_GG (by fun_prop) _ _)
    have i1 : IntervalIntegrable (fun x => τ * ((-w + 1 * x) * stp T.s (T.pg (12 * j + 24)) x)) volume w (w + d) := (ii _ _).const_mul τ
    refine ii_le hle i1 i2 (fun x h1 h2 => ?_)
    have e : y2 + τ * (x - x2) + ell τ = y2 + d + τ * (x - w) := by rw [hd, hw]; ring
    have := col_low P hj (x := x) (p := y2 + d) (q := y2 + τ * (x - x2) + ell τ) (by linarith) (by linarith)
      (by rw [e]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1.le)]) y0 (by rw [e]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2)])
    calc _ = (y2 + τ * (x - x2) + ell τ - (y2 + d)) * stp T.s (T.pg (12 * j + 24)) x := by rw [e]; ring
      _ ≤ _ := this
  refine le_trans ?_ s1
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ t0.le
  have s2 := intervalIntegral.integral_add_adjacent_intervals (ii w (w + d)) (ii (w + d) (w + 12 * 4194304))
  have s3 : ∫ x in w + d..w + 12 * 4194304, (-w + 1 * x) * stp T.s (T.pg (12 * j + 24)) x ≤ 12 * 4194304 * (12 * 4194304 - d) * bm := by
    have hle : w + d ≤ w + 12 * 4194304 := by linarith
    have : ∫ x in w + d..w + 12 * 4194304, (-w + 1 * x) * stp T.s (T.pg (12 * j + 24)) x ≤ ∫ _ in w + d..w + 12 * 4194304, 12 * 4194304 * bm := by
      refine ii_le hle (ii _ _) (continuous_const.intervalIntegrable _ _) (fun x h1 h2 => ?_)
      have b0 : 0 ≤ stp T.s (T.pg (12 * j + 24)) x := stp_nonneg (pg_nonneg _) _
      have b1 : stp T.s (T.pg (12 * j + 24)) x ≤ bm := by unfold stp; split_ifs; exacts [hbm _, hbm0]
      exact mul_le_mul (by linarith) b1 b0 (by norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have s4 : ∫ x in w..w + 12 * 4194304, (-w + 1 * x) * stp T.s (T.pg (12 * j + 24)) x = mo T.s (T.pg (12 * j + 24)) w := by
    unfold mo; congr 1; funext x; ring
  linarith
end SqCover
