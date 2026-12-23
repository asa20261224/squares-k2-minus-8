import SqCover.AreaLower
/-! The tables of the checker as integrals of the density. -/
namespace SqCover
open MeasureTheory Set

/-- the relations between the tables that the proof uses -/
structure TabOK (T : Tab) : Prop where
  sym : ∀ i < T.s, ∀ k < T.s, at' T.g T.s i k = at' T.g T.s k i
  z0 : ∀ i < T.s, at' T.z T.s i 0 = 0
  z1 : ∀ i < T.s, ∀ k, k + 1 < T.s → at' T.z T.s i (k + 1) = at' T.z T.s i k + at' T.g T.s i k
  f0 : ∀ i < T.s, at' T.f T.s i 0 = 0
  f1 : ∀ i < T.s, ∀ k, k + 1 < T.s → at' T.f T.s i (k + 1) = at' T.f T.s i k + (2 * k + 1) * at' T.g T.s i k
  m0 : ∀ i < T.s, at' T.m T.s i 0 = 0
  m1 : ∀ i < T.s, ∀ k, k + 1 < T.s → at' T.m T.s i (k + 1) = at' T.m T.s i k + at' T.z T.s k i
  p0 : ∀ i < T.s, at' T.zp T.s i 0 = 0
  p1 : ∀ i < T.s, ∀ k, k + 1 < T.s → at' T.zp T.s i (k + 1) = at' T.zp T.s i k + (at' T.g T.s i k - at' T.g T.s (i - 1) k)
  n0 : ∀ i < T.s, at' T.zn T.s i 0 = 0
  n1 : ∀ i < T.s, ∀ k, k + 1 < T.s → at' T.zn T.s i (k + 1) = at' T.zn T.s i k + (at' T.g T.s (i - 1) k - at' T.g T.s i k)
  c3 : ∀ i < T.s, ∀ k < T.s, ∀ i' < T.s, ∀ k' < T.s, i ≤ i' + 1 → i' ≤ i + 1 → k ≤ k' + 1 → k' ≤ k + 1 → at' T.g T.s i' k' ≤ at' T.c3 T.s i k
  l0 : ∀ I < T.K, at' T.lz T.s I 0 = 0
  l1 : ∀ I < T.K, ∀ k, k + 1 < T.s → at' T.lz T.s I (k + 1) = at' T.lz T.s I k + at' T.ld T.s I k

/-- the density of a table as a real function of the cell -/
def Tab.dens (T : Tab) (i k : ℕ) : ℝ := at' T.g T.s i k

theorem Tab.dens_nonneg (T : Tab) (i k : ℕ) : 0 ≤ T.dens i k := Nat.cast_nonneg _

/-- twice the first moment of a step function -/
noncomputable def Mom (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, 2 * t * stp n a t

theorem ii_mom (n : ℕ) (a : ℕ → ℝ) (c m x y : ℝ) : IntervalIntegrable (fun t => (c + m * t) * stp n a t) volume x y :=
  (intervalIntegrable_stp n a x y).continuousOn_mul (by fun_prop)
theorem ii_mom' (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) : IntervalIntegrable (fun t => 2 * t * stp n a t) volume x y :=
  (intervalIntegrable_stp n a x y).continuousOn_mul (by fun_prop)

theorem Mom_sub (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) : Mom n a y - Mom n a x = ∫ t in x..y, 2 * t * stp n a t :=
  intervalIntegral.integral_interval_sub_left (ii_mom' _ _ _ _) (ii_mom' _ _ _ _)

theorem integral_linear (x y : ℝ) : ∫ t in x..y, t = (y ^ 2 - x ^ 2) / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := x) (b := y) (fun t : ℝ => t) (x + y)
  rw [show x + y - y = x by ring, show x + y - x = y by ring, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem mom_cell {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x y : ℝ} (h0 : (k:ℝ) * 4194304 ≤ x) (hxy : x ≤ y) (h1 : y ≤ (k + 1) * 4194304) :
    ∫ t in x..y, 2 * t * stp n a t = a k * (y ^ 2 - x ^ 2) := by
  have : ∫ t in x..y, 2 * t * stp n a t = ∫ t in x..y, 2 * a k * t := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have t1 : (k:ℝ) * 4194304 < t := h0.trans_lt ht.1
    have t2 : t ≤ (k + 1) * 4194304 := ht.2.trans h1
    have t3 : 0 < t := lt_of_le_of_lt (by positivity) t1
    have t4 : t ≤ n * 4194304 := t2.trans (by
      have : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
      nlinarith)
    simp only [stp, t3, t4, and_self, ite_true, cel_eq t1 t2]; ring
  rw [this, intervalIntegral.integral_const_mul, integral_linear]; ring

theorem Mom_grid (n : ℕ) (a : ℕ → ℝ) : ∀ k ≤ n, Mom n a (k * 4194304) = (∑ l ∈ Finset.range k, (2 * l + 1) * a l) * 4194304 ^ 2 := by
  intro k
  induction k with
  | zero => intro _; simp [Mom]
  | succ k ih =>
    intro hk
    have h := Mom_sub n a (k * 4194304) ((k + 1 : ℕ) * 4194304)
    rw [mom_cell a (by omega : k < n) le_rfl (by push_cast; linarith) (by push_cast; exact le_rfl), ih (by omega)] at h
    rw [Finset.sum_range_succ]; push_cast at h ⊢; linarith

theorem div_facts {v n : ℕ} (hv : v < n * 4194304) : v / 4194304 < n ∧ (((v / 4194304 : ℕ) : ℝ) * 4194304 ≤ v) ∧ ((v:ℝ) ≤ ((v / 4194304 : ℕ) + 1) * 4194304) ∧
    ((v % 4194304 : ℕ) : ℝ) = v - ((v / 4194304 : ℕ) : ℝ) * 4194304 := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact_mod_cast (by omega : v / 4194304 * 4194304 ≤ v)
  · exact_mod_cast (by omega : v ≤ (v / 4194304 + 1) * 4194304)
  · have : v % 4194304 + v / 4194304 * 4194304 = v := by omega
    have : ((v % 4194304 : ℕ) : ℝ) + ((v / 4194304 : ℕ) : ℝ) * 4194304 = v := by exact_mod_cast this
    linarith

variable {T : Tab}

theorem pwl_z (h : TabOK T) {i : ℕ} (hi : i < T.s) : Pwl T.s (at' T.g T.s i) (at' T.z T.s i) (Stp T.s (T.dens i)) :=
  pwl_Stp (partial_sums (h.z0 i hi) (h.z1 i hi))
theorem zAt_eq (h : TabOK T) {i v : ℕ} (hi : i < T.s) (hv : v < T.s * 4194304) : (zAt T i v : ℝ) = Stp T.s (T.dens i) v :=
  ((pwl_z h hi).nat (div_facts hv).1).symm
theorem mAt_eq (h : TabOK T) {i v : ℕ} (hi : i < T.s) (hv : v < T.s * 4194304) : (mAt T i v : ℝ) = Stp T.s (fun k => (at' T.z T.s k i : ℝ)) v :=
  ((pwl_Stp (a := fun k => at' T.z T.s k i) (partial_sums (h.m0 i hi) (h.m1 i hi))).nat (div_facts hv).1).symm
theorem kAt_pos (h : TabOK T) {i v : ℕ} (hi : i < T.s) (hv : v < T.s * 4194304) :
    (kAt T true i v : ℝ) = Stp T.s (fun k => ((at' T.g T.s i k - at' T.g T.s (i - 1) k : ℕ) : ℝ)) v :=
  ((pwl_Stp (a := fun k => at' T.g T.s i k - at' T.g T.s (i - 1) k) (partial_sums (h.p0 i hi) (h.p1 i hi))).nat (div_facts hv).1).symm
theorem kAt_neg (h : TabOK T) {i v : ℕ} (hi : i < T.s) (hv : v < T.s * 4194304) :
    (kAt T false i v : ℝ) = Stp T.s (fun k => ((at' T.g T.s (i - 1) k - at' T.g T.s i k : ℕ) : ℝ)) v :=
  ((pwl_Stp (a := fun k => at' T.g T.s (i - 1) k - at' T.g T.s i k) (partial_sums (h.n0 i hi) (h.n1 i hi))).nat (div_facts hv).1).symm

theorem fAt_eq (h : TabOK T) {i v : ℕ} (hi : i < T.s) (hv : v < T.s * 4194304) : (fAt T i v : ℝ) = Mom T.s (T.dens i) v := by
  obtain ⟨d1, d2, d3, d4⟩ := div_facts hv
  have hs := partial_sums (a := fun k => (2 * k + 1) * at' T.g T.s i k) (h.f0 i hi) (h.f1 i hi) _ d1
  have hm := Mom_sub T.s (T.dens i) ((v / 4194304 : ℕ) * 4194304) v
  rw [mom_cell _ d1 le_rfl d2 d3, Mom_grid _ _ _ d1.le] at hm
  change ((at' T.f T.s i (v / 4194304) * (U * U) + at' T.g T.s i (v / 4194304) * (v * v - v / 4194304 * U * (v / 4194304 * U)) : ℕ) : ℝ) = _
  have hle : v / 4194304 * U * (v / 4194304 * U) ≤ v * v := Nat.mul_le_mul (Nat.div_mul_le_self v 4194304) (Nat.div_mul_le_self v 4194304)
  rw [hs]; push_cast [Nat.cast_sub hle]
  unfold Tab.dens at *
  linarith

/-- the mass left of a grid line, row by row -/
theorem GG_grid (h : TabOK T) {i : ℕ} (hi : i < T.s) (y : ℝ) : GG T.s T.dens (i * 4194304) y = 4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y := by
  change Stp T.s (fun j => stp T.s (T.dens j) y) (i * 4194304) = _
  rw [Stp_grid _ _ _ hi.le]
  by_cases hy : 0 < y ∧ y ≤ T.s * 4194304
  · have hc := cel_lt hy.1 hy.2
    simp only [stp, hy, and_self, ite_true]
    rw [partial_sums (h.z0 _ hc) (h.z1 _ hc) i hi]; push_cast
    rw [mul_comm]; congr 1
    apply Finset.sum_congr rfl
    intro l hl
    unfold Tab.dens
    rw [h.sym l (by have := Finset.mem_range.1 hl; omega) _ hc]
  · simp only [stp, hy, ite_false]; simp

/-- the row `y` as a piecewise linear function -/
theorem pwl_row (h : TabOK T) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ T.s * 4194304) :
    Pwl T.s (fun i => at' T.g T.s i (cel y)) (at' T.z T.s (cel y)) (fun x => GG T.s T.dens x y) := by
  have hc := cel_lt h0 h1
  have : (fun x => GG T.s T.dens x y) = Stp T.s (fun i => ((at' T.g T.s i (cel y) : ℕ) : ℝ)) := by
    funext x
    change Stp T.s (fun j => stp T.s (T.dens j) y) x = _
    congr 1; funext j; simp only [stp, h0, h1, and_self, ite_true]; rfl
  rw [this]
  apply pwl_Stp
  intro k hk
  rw [partial_sums (h.z0 _ hc) (h.z1 _ hc) k hk]
  apply Finset.sum_congr rfl
  intro l hl
  exact h.sym _ hc _ (by have := Finset.mem_range.1 hl; omega)

theorem m2_eq (h : TabOK T) {x y : ℕ} (hx : x < T.s * 4194304) (hy : y < T.s * 4194304) : (m2 T x y : ℝ) = MM T.s T.dens x y := by
  obtain ⟨d1, d2, d3, d4⟩ := div_facts hx
  have e : ∀ t : ℝ, GG T.s T.dens x t = 4194304 * stp T.s (fun k => (at' T.z T.s k (x / 4194304) : ℝ)) t + (x % 4194304 : ℕ) * stp T.s (T.dens (x / 4194304)) t := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ T.s * 4194304
    · rw [(pwl_row h ht.1 ht.2).cell _ d1 x d2 d3, d4]
      simp only [stp, ht, and_self, ite_true]; unfold Tab.dens; ring
    · have : GG T.s T.dens x t = 0 := by
        change Stp T.s (fun j => stp T.s (T.dens j) t) x = _
        simp only [stp, ht, ite_false, Stp]; simp
      rw [this]; simp only [stp, ht, ite_false]; ring
  unfold MM
  simp only [e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_stp _ _ _ _).const_mul _) ((intervalIntegrable_stp _ _ _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change ((mAt T (x / 4194304) y * 4194304 + zAt T (x / 4194304) y * (x % 4194304) : ℕ) : ℝ) = 4194304 * Stp _ _ _ + _ * Stp _ _ _
  push_cast
  rw [mAt_eq h d1 hy, zAt_eq h d1 hy]; ring
end SqCover
