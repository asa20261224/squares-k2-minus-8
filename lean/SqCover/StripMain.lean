import SqCover.Strip
/-! The lines, and the lemma on almost upright squares. -/
namespace SqCover
open MeasureTheory Set

/-- the vertical lines to first order: `z` is the distance from the leftmost corner to the first line on its right -/
theorem vnode_low {Tj T' ξ η e z : ℝ} (T0 : 0 ≤ Tj) (T1 : 0 ≤ T') {i I : ℕ} (a : 12 * I + 12 ≤ i) (b : i < 12 * I + 24) (ξ0 : 0 ≤ ξ) (ξ1 : ξ < 1)
    (hz : z = 12 * I + 24 - i - ξ) (e0 : 0 ≤ e) (e1 : e < 1) (η0 : 0 ≤ η) (η1 : η < 1) :
    (e ≤ z → (1 - ξ) * vnode Tj T' i + ξ * vnode Tj T' (i + 1) - 12 * e * Tj - 11 * η * T' ≤ T' * z - Tj * (z - e)) ∧
    (12 - η ≤ z → (1 - ξ) * vnode Tj T' i + ξ * vnode Tj T' (i + 1) - 12 * e * Tj - 11 * η * T' ≤ -(Tj * (z - e))) ∧
    (z ≤ e → (1 - ξ) * vnode Tj T' i + ξ * vnode Tj T' (i + 1) - 12 * e * Tj - 11 * η * T' ≤ T' * z - Tj * (z + 12 - e)) := by
  obtain ⟨u, rfl⟩ : ∃ u, i = 12 * I + 12 + u := ⟨i - (12 * I + 12), by omega⟩
  have hu : u ≤ 11 := by omega
  have hz' : z = 12 - u - ξ := by rw [hz]; push_cast; ring
  have m0 : (12 * I + 12 + u) % 12 = u := by omega
  have p1 := mul_nonneg T0 e0
  have p2 := mul_nonneg T1 η0
  have p3 := mul_nonneg T1 (by linarith : 0 ≤ 1 - ξ)
  have p4 := mul_nonneg T0 ξ0
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    have v0 : vnode Tj T' (12 * I + 12 + 0) = -(12 * Tj) := by unfold vnode; rw [m0]; simp
    have v1 : vnode Tj T' (12 * I + 12 + 0 + 1) = 11 * (T' - Tj) := by
      unfold vnode; rw [show (12 * I + 12 + 0 + 1) % 12 = 1 by omega]; norm_num
    rw [v0, v1, hz']
    push_cast
    refine ⟨fun _ => by nlinarith, fun h => ?_, fun h => by linarith⟩
    nlinarith [mul_nonneg T1 (by linarith : 0 ≤ η - ξ)]
  · rcases Nat.lt_or_ge u 11 with h1 | h1
    · have v0 : vnode Tj T' (12 * I + 12 + u) = (12 - u) * (T' - Tj) := by unfold vnode; rw [m0, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have v1 : vnode Tj T' (12 * I + 12 + u + 1) = (12 - (u + 1)) * (T' - Tj) := by
        unfold vnode; rw [show (12 * I + 12 + u + 1) % 12 = u + 1 by omega, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; push_cast; ring
      have hu1 : (1:ℝ) ≤ u := by exact_mod_cast h0
      have hu2 : (u:ℝ) + 1 ≤ 11 := by exact_mod_cast h1
      rw [v0, v1, hz']
      exact ⟨fun _ => by nlinarith, fun h => by linarith, fun h => by linarith⟩
    · have h2 : u = 11 := by omega
      subst h2
      have v0 : vnode Tj T' (12 * I + 12 + 11) = T' - Tj := by unfold vnode; rw [m0]; norm_num
      have v1 : vnode Tj T' (12 * I + 12 + 11 + 1) = -(12 * Tj) := by unfold vnode; rw [show (12 * I + 12 + 11 + 1) % 12 = 0 by omega]; simp
      rw [v0, v1, hz']
      push_cast
      refine ⟨fun _ => by nlinarith, fun h => by linarith, fun h => ?_⟩
      nlinarith [mul_nonneg T0 (by linarith : 0 ≤ e - (1 - ξ))]

variable {T : Tab} {τ d x2 y2 ξ η δ : ℝ} {i j : ℕ}

/-- the vertical lines -/
theorem vert_part (P : Per T) (H : Place τ d x2 y2 i j ξ η δ) {m : ℝ} (m0 : 0 ≤ m) (m1 : -(δ - η) ≤ m) :
    4194304 * (∑ k ∈ Finset.range 12, T.pv (12 * j + 24 + k) + T.pv (12 * j + 36) * (δ - η) - (T.pv (12 * j + 35) - T.pv (12 * j + 36)) * m - T.pv (12 * j + 24) * δ
      + τ * ((1 - ξ) * vnode (T.pv (12 * j + 24)) (T.pv (12 * j + 36)) i + ξ * vnode (T.pv (12 * j + 24)) (T.pv (12 * j + 36)) (i + 1)
        - 12 * (τ * (12 - η)) * T.pv (12 * j + 24) - 11 * η * T.pv (12 * j + 36)))
      ≤ ∑ I ∈ Finset.range T.K, T.vert (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I := by
  obtain ⟨t0, η2, e0, e1, e2⟩ := H.small
  have hx1 := H.x1
  obtain ⟨D, ht, hd, hx, hy, η0, η1, ξ0, ξ1, i0, i1, δ0, δ1, hj⟩ := H
  have hjr : (j:ℝ) ≤ 11 := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ir0 : (167:ℝ) ≤ i := by exact_mod_cast i0
  have ir1 : (i:ℝ) + 1 ≤ 180 := by exact_mod_cast i1
  have hs : T.s = 372 := P.s
  have hed : τ * d = 4194304 * (τ * (12 - η)) := by rw [hd]; ring
  have hell : ell τ = d + τ * (τ * d) := by rw [D.hd]; ring
  have T0 : 0 ≤ T.pv (12 * j + 24) := pv_nonneg _
  have T1 : 0 ≤ T.pv (12 * j + 36) := pv_nonneg _
  obtain ⟨X, ⟨I, hX⟩, X0, X1, hA, hB, hC⟩ := vert_low (x2 := x2) (y2 := y2) P D (by rw [hx1]; linarith) (by rw [hx1]; linarith) (by rw [hy, hed, hd]; linarith)
  have i2 : i < 12 * I + 24 := by
    have : (i:ℝ) < 12 * I + 24 := by rw [hx1, hX] at X0; linarith
    exact_mod_cast this
  have i3 : 12 * I + 12 ≤ i := by
    have : (12:ℝ) * I + 24 < i + 13 := by rw [hx1, hX] at X1; linarith
    have : 12 * I + 24 < i + 13 := by exact_mod_cast this
    omega
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 12 * I + 24 - i - ξ := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3⟩ := vnode_low (e := τ * (12 - η)) (z := z) T0 T1 i3 i2 ξ0 ξ1 hz e0 (by linarith) η0 (by linarith)
  have hXz : X = 4194304 * (i + ξ + z) := by rw [hX, hz]; ring
  have z0 : 0 ≤ z := by rw [hXz, hx1] at X0; linarith
  have z1 : z ≤ 12 := by rw [hXz, hx1] at X1; linarith
  have tz : τ * z ≤ 1 / 90 := by nlinarith
  have tz0 : 0 ≤ τ * z := mul_nonneg t0.le z0
  have te : τ * (τ * (12 - η)) ≤ 1 / 1000 := by nlinarith
  have te0 : 0 ≤ τ * (τ * (12 - η)) := mul_nonneg t0.le e0
  have dj : T.pv (12 * j + 35 + 1) ≤ T.pv (12 * j + 35) := by
    have := P.hv (j + 1) (by omega)
    rwa [show 12 * (j + 1) + 24 = 12 * j + 35 + 1 by ring, show 12 * (j + 1) + 23 = 12 * j + 35 by ring] at this
  have dj' : T.pv (12 * j + 23 + 1) ≤ T.pv (12 * j + 23) := P.hv j (by omega)
  -- the upper and the lower end
  have up : ∀ r x : ℝ, x = 4194304 * (12 * j + 36 + r) → δ - η ≤ r → r ≤ 1 →
      4194304 * (∑ l ∈ Finset.range (12 * j + 24), T.pv l + ∑ k ∈ Finset.range 12, T.pv (12 * j + 24 + k) + T.pv (12 * j + 36) * r - (T.pv (12 * j + 35) - T.pv (12 * j + 36)) * m) ≤ Stp T.s T.pv x := by
    intro r x h1 h2 h3
    have := Stp_lo (n := T.s) (a := T.pv) (k := 12 * j + 35) (x := x) (r := r) (w := δ - η) (m := m) (by omega) dj (by rw [h1]; push_cast; ring) (by linarith) h3 h2 m0 m1
    rw [sum_block, show 12 * j + 35 + 1 = 12 * j + 36 from rfl, show 12 * j + 23 + 1 = 12 * j + 24 from rfl] at this
    exact this
  have lo : ∀ r x : ℝ, x = 4194304 * (12 * j + 24 + r) → -1 ≤ r → r ≤ 1 →
      Stp T.s T.pv x ≤ 4194304 * (∑ l ∈ Finset.range (12 * j + 24), T.pv l + T.pv (12 * j + 24) * r) := by
    intro r x h1 h2 h3
    have := Stp_up (n := T.s) (a := T.pv) (k := 12 * j + 23) (x := x) (r := r) (by omega) dj' (by rw [h1]; push_cast; ring) h2 h3
    rw [show 12 * j + 23 + 1 = 12 * j + 24 from rfl] at this
    exact this
  rcases le_total z (τ * (12 - η)) with c1 | c1
  · -- two chords
    have k1 := hC (by rw [hXz, hx]; linarith)
    have k2 := up (δ - η + τ * z) (y2 + τ * (X - x2) + ell τ) (by rw [hy, hXz, hell, hed, hx, hd]; ring) (by linarith) (by linarith)
    have k3 := lo (δ + τ * (z + 12 - τ * (12 - η))) (y2 + τ * (X + 12 * 4194304 - x2)) (by rw [hy, hXz, hx]; ring) (by linarith) (by linarith)
    have k4 := mul_le_mul_of_nonneg_left (v3 c1) t0.le
    linarith
  · rcases le_total z (12 - η) with c2 | c2
    · have k1 := hA (by rw [hXz, hx]; linarith) (by rw [hXz, hx1, hd]; linarith)
      have k2 := up (δ - η + τ * z) (y2 + τ * (X - x2) + ell τ) (by rw [hy, hXz, hell, hed, hx, hd]; ring) (by linarith) (by linarith)
      have k3 := lo (δ + τ * (z - τ * (12 - η))) (y2 + τ * (X - x2)) (by rw [hy, hXz, hx]; ring) (by linarith) (by linarith)
      have k4 := mul_le_mul_of_nonneg_left (v1 c1) t0.le
      linarith
    · have k1 := hB (by rw [hXz, hx1, hd]; linarith)
      have k2 := up (δ - η) (y2 + d) (by rw [hy, hd]; ring) le_rfl (by linarith)
      have k3 := lo (δ + τ * (z - τ * (12 - η))) (y2 + τ * (X - x2)) (by rw [hy, hXz, hx]; ring) (by linarith) (by linarith)
      have k4 := mul_le_mul_of_nonneg_left (v2 c2) t0.le
      linarith
/-- a constant added to a step function -/
theorem stp_int_add {n : ℕ} (a : ℕ → ℝ) (c : ℝ) {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ n * 4194304) :
    ∫ t in x..y, stp n (fun i => a i + c) t = (∫ t in x..y, stp n a t) + c * (y - x) := by
  have e : ∫ t in x..y, stp n (fun i => a i + c) t = ∫ t in x..y, (stp n a t + c) := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have : 0 < t ∧ t ≤ n * 4194304 := ⟨h0.trans_lt ht.1, ht.2.trans h1⟩
    simp only [stp, this, and_self, ite_true]
  rw [e, intervalIntegral.integral_add (intervalIntegrable_stp _ _ _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem Stp_kink {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k + 1 < n) {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ 1) :
    Stp n a (4194304 * (k + 1 + r)) = 4194304 * (∑ l ∈ Finset.range (k + 1), a l + kink (a k) (a (k + 1)) r) := by
  rcases le_total r 0 with h | h
  · rw [Stp_neg a (k := k) (r := r) (by omega) (by push_cast; ring) h0 h, kink_neg h]
  · rw [Stp_pos a (k := k + 1) (r := r) hk (by push_cast; ring) h h1, kink_pos h]

/-- the horizontal lines -/
theorem hori_part (P : Per T) (H : Place τ d x2 y2 i j ξ η δ) {σ : ℝ} (gain : j ≠ 0 → ∀ i, T.pl (j + 1) i + σ ≤ T.pl j i) (hw : j = 0 → 0 ≤ δ) :
    ∃ l G : ℝ, 0 ≤ l ∧ (0 ≤ δ ∨ δ = -(τ * l)) ∧ (ξ - 1 + τ * (12 - η) + l ≤ 0 → G ≤ 6 * τ * T.pl (j + 1) i) ∧
      (G ≤ 6 * τ * T.pl (j + 1) i ∨ G ≤ 6 * τ * T.pl (j + 1) (i + 1) ∨ G ≤ τ * (12 * T.pl (j + 1) i - 6 * T.pl (j + 1) (i + 1)) + τ * η * T.pl (j + 1) (i + 1)) ∧
      4194304 * (∑ m ∈ Finset.range 12, T.pl (j + 1) m - G + σ * l) ≤ ∑ I ∈ Finset.range T.K, T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I := by
  obtain ⟨t0, η2, e0, e1, e2⟩ := H.small
  have hx1 := H.x1
  obtain ⟨D, ht, hd, hx, hy, η0, η1, ξ0, ξ1, i0, i1, δ0, δ1, hj⟩ := H
  have hjr : (j:ℝ) ≤ 11 := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ir0 : (167:ℝ) ≤ i := by exact_mod_cast i0
  have ir1 : (i:ℝ) + 1 ≤ 180 := by exact_mod_cast i1
  have hs : T.s = 372 := P.s
  have hs' : ((T.s : ℕ) : ℝ) = 372 := by rw [hs]; norm_num
  have hed : τ * d = 4194304 * (τ * (12 - η)) := by rw [hd]; ring
  have hell : ell τ - 12 * 4194304 = 4194304 * (12 * τ ^ 2 - η - η * τ ^ 2) := by rw [D.hd, hd]; ring
  have s0 := pl_nonneg (T := T) (j + 1) i
  have s1 := pl_nonneg (T := T) (j + 1) (i + 1)
  have one : T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) (j + 1) ≤ ∑ I ∈ Finset.range T.K, T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I :=
    Finset.single_le_sum (f := fun I => T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) I) (fun i _ => hori_nonneg _ _) (Finset.mem_range.2 (by rw [P.K]; omega))
  rcases le_or_gt η δ with hc | hc
  · -- the line lies below the leftmost corner
    refine ⟨0, 0, le_rfl, Or.inl (η0.trans hc), fun _ => by positivity, Or.inl (by positivity), ?_⟩
    have := hori_in (x2 := x2) (y2 := y2) P D (j := j + 1) (by omega) (by rw [hx1]; linarith) (by rw [hx]; linarith) (by push_cast; rw [hy, hed]; linarith) (by push_cast; rw [hy, hd]; linarith)
    linarith
  · -- it lies above
    obtain ⟨l, h, hl, hh, hh6, hlh, hcase, hl2⟩ : ∃ l h : ℝ, 0 ≤ l ∧ 0 ≤ h ∧ h ≤ 6 * τ ∧ τ * (h + l) = η - δ ∧ ((0 ≤ δ ∧ l = 0) ∨ (δ < 0 ∧ δ = -(τ * l))) ∧ l ≤ 1 / 2 := by
      rcases le_or_gt 0 δ with h0 | h0
      · refine ⟨0, (η - δ) / τ, le_rfl, div_nonneg (by linarith) t0.le, ?_, by field_simp; ring, Or.inl ⟨h0, rfl⟩, by norm_num⟩
        rw [div_le_iff₀ t0]; nlinarith
      · refine ⟨-δ / τ, η / τ, div_nonneg (by linarith) t0.le, div_nonneg η0 t0.le, ?_, by field_simp; ring, Or.inr ⟨h0, by field_simp⟩, ?_⟩
        · rw [div_le_iff₀ t0]; nlinarith
        · rw [div_le_iff₀ t0]; linarith
    obtain ⟨g1, g2⟩ := loss_bound (s0 := T.pl (j + 1) i) (s1 := T.pl (j + 1) (i + 1)) (r := ξ - 1) (h := h) (e := τ * (12 - η)) (l := l) (τ := τ) (η := η)
      s0 s1 (by linarith) hh6 e1 (by linarith) hl (by nlinarith)
    refine ⟨l, _, hl, hcase.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2), g1, g2, ?_⟩
    -- the upper line
    have q1 : τ * η ≤ τ ^ 2 / 100 := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 η1), mul_nonneg (sq_nonneg τ) (by linarith : 0 ≤ 1 / 100 - 6 * τ)]
    have q2 : η * τ ^ 2 ≤ τ ^ 2 / 1000 := by nlinarith [mul_nonneg (sq_nonneg τ) (sub_nonneg.2 η2)]
    have q3 : -(τ * δ) ≤ τ ^ 2 / 2 := by nlinarith [mul_nonneg t0.le (by linarith : 0 ≤ δ + τ / 2)]
    have u := hori_up (x2 := x2) (y2 := y2) P D (j := j + 1) (by omega) (by rw [hx1]; linarith) (by rw [hx1]; linarith) (m := 4194304 * (h + l))
      (by rw [hy, hd, show τ * (4194304 * (h + l)) = 4194304 * (τ * (h + l)) by ring, hlh]; push_cast; ring) (by positivity)
      (by rw [hell, show τ * (τ * (4194304 * (h + l))) = 4194304 * (τ * (τ * (h + l))) by ring, hlh]; nlinarith)
    have per := per_int (pl_per (T := T) (j + 1)) (n := T.s) (x := x2 - τ * d) (by rw [hx1]; linarith) (by rw [hx1, hs']; linarith)
    have F := fun r (h0 : -1 ≤ r) (h1 : r ≤ 1) => Stp_kink (T.pl (j + 1)) (n := T.s) (k := i) (by omega) (r := r) h0 h1
    have f1 := F (ξ - 1) (by linarith) (by linarith)
    have f2 := F (ξ - 1 + h + l) (by linarith) (by linarith)
    have f3 := F (ξ - 1 + τ * (12 - η)) (by linarith) (by linarith)
    have f4 := F (ξ - 1 + τ * (12 - η) + l) (by linarith) (by linarith)
    rw [show (4194304:ℝ) * (i + 1 + (ξ - 1)) = x2 - τ * d by rw [hx1]; ring] at f1
    rw [show (4194304:ℝ) * (i + 1 + (ξ - 1 + h + l)) = x2 - τ * d + 4194304 * (h + l) by rw [hx1]; ring] at f2
    rw [show (4194304:ℝ) * (i + 1 + (ξ - 1 + τ * (12 - η))) = x2 by rw [hx]; ring] at f3
    rw [show (4194304:ℝ) * (i + 1 + (ξ - 1 + τ * (12 - η) + l)) = x2 + 4194304 * l by rw [hx]; ring] at f4
    rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · subst c2
      simp only [add_zero, mul_zero] at f2 f3 u ⊢
      linarith
    · have hj1 : j ≠ 0 := fun h => by have := hw h; linarith
      have v := hori_low (x2 := x2) (y2 := y2) P D (j := j) (by omega) (by rw [hx]; linarith) (by rw [hx]; linarith) (m := 4194304 * l)
        (by rw [hy, show τ * (4194304 * l) = 4194304 * (τ * l) by ring]; linarith) (by positivity) (by rw [hd]; linarith)
      have w1 : Stp T.s (T.pl (j + 1)) (x2 + 4194304 * l) - Stp T.s (T.pl (j + 1)) x2 + σ * (4194304 * l) ≤ Stp T.s (T.pl j) (x2 + 4194304 * l) - Stp T.s (T.pl j) x2 := by
        rw [Stp_sub, Stp_sub]
        have k1 := stp_int_add (n := T.s) (T.pl (j + 1)) σ (x := x2) (y := x2 + 4194304 * l) (by rw [hx]; linarith) (by linarith) (by rw [hs', hx]; linarith)
        have k2 := stp_int_le (n := T.s) (a := fun i => T.pl (j + 1) i + σ) (b := T.pl j) (x := x2) (y := x2 + 4194304 * l) (by linarith) (fun i _ _ => gain hj1 i)
        rw [k1, show x2 + 4194304 * l - x2 = 4194304 * l by ring] at k2
        exact k2
      have two := two_terms (K := T.K) (J := j) (f := T.hori (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ))) (hori_nonneg _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [P.K]; omega)), ite_eq_right_of_eq_false _ _ (eq_false (by rw [P.K]; omega))] at two
      linarith

/-- An almost upright square in the periodic part has measure at least 1 if its lowest corner lies near a line `y = 12 j`. -/
theorem strip_place (h : TabOK T) (P : Per T) (H : Place τ d x2 y2 i j ξ η δ) {κ σ bh bh' sh : ℝ} (S : StripRow T j κ σ bh bh' sh) (hw : j = 0 → 0 ≤ δ) :
    144 * T.sc * 4194304 ^ 2 ≤ T.mass (sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ)) := by
  obtain ⟨l, G, hl, hδ, G0, G1, hor⟩ := hori_part P H S.gain hw
  obtain ⟨m, m0, m1, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ -(δ - η) ≤ m ∧ ((0 ≤ δ - η ∧ m = 0) ∨ (δ - η ≤ 0 ∧ m = -(δ - η))) := by
    rcases le_total 0 (δ - η) with h | h
    · exact ⟨0, le_rfl, by linarith, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-(δ - η), by linarith, le_rfl, Or.inr ⟨h, rfl⟩⟩
  have ar := area_part h P H S.b S.b' m0 m1
  have ve := vert_part P H m0 m1
  obtain ⟨t0, η2, e0, e1, e2⟩ := H.small
  have T0 : 0 ≤ T.pv (12 * j + 24) := pv_nonneg _
  have T1 : 0 ≤ T.pv (12 * j + 36) := pv_nonneg _
  have dj : T.pv (12 * j + 36) ≤ T.pv (12 * j + 35) := by
    have := P.hv (j + 1) (by have := H.hj; omega)
    rwa [show 12 * (j + 1) + 24 = 12 * j + 36 by ring, show 12 * (j + 1) + 23 = 12 * j + 35 by ring] at this
  have dr : T.pr (12 * j + 36) ≤ T.pr (12 * j + 35) := by
    have := pr_drop P (j := j + 1) (by have := H.hj; omega)
    rwa [show 12 * (j + 1) + 24 = 12 * j + 36 by ring, show 12 * (j + 1) + 23 = 12 * j + 35 by ring] at this
  have he := height_terms (p := T.pr (12 * j + 24) + T.pv (12 * j + 24)) (p' := T.pr (12 * j + 36) + T.pv (12 * j + 36)) (q := T.pr (12 * j + 35) + T.pv (12 * j + 35))
    (δ := δ) (η := η) (w := δ - η) (m := m) (τ := τ) (l := l) S.p0 (add_le_add dr dj) (add_nonneg (pr_nonneg _) T0) H.η0 t0 rfl hl hm hδ
  have n0 := S.n0 i; have n1 := S.n1 i; have n2 := S.n2 i; have n3 := S.n3 i
  unfold Tab.node at n0 n1 n2 n3
  have fi := strip_final (τ := τ) (η := η) (e := τ * (12 - η)) (ξ := ξ) (l := l) (κ := κ) (σ := σ) (q := T.pr (12 * j + 35) + T.pv (12 * j + 35)) (bh := bh) (bh' := bh') (sh := sh)
    (s0 := T.pl (j + 1) i) (s1 := T.pl (j + 1) (i + 1)) (Tj := T.pv (12 * j + 24)) (T' := T.pv (12 * j + 36))
    (A0 := (mu12 (T.pg (12 * j + 36)) i - mu12 (T.pg (12 * j + 24)) i) / 2 + vnode (T.pv (12 * j + 24)) (T.pv (12 * j + 36)) i)
    (A1 := (mu12 (T.pg (12 * j + 36)) (i + 1) - mu12 (T.pg (12 * j + 24)) (i + 1)) / 2 + vnode (T.pv (12 * j + 24)) (T.pv (12 * j + 36)) (i + 1)) (G := G)
    t0 H.ht H.η0 H.η1 e0 e1 H.ξ0 H.ξ1.le hl (pl_nonneg _ _) (pl_nonneg _ _) (S.s _) (S.s _) (add_nonneg (pr_nonneg _) (pv_nonneg _)) ((pg_nonneg _ 0).trans (S.b 0)) ((pg_nonneg _ 0).trans (S.b' 0)) T0 T1
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [S.S1]) (by linarith [S.S2]) G0 G1
  have full := S.full
  unfold Tab.mass
  have total : 144 * (T.sc : ℝ) * 4194304 ^ 2 ≤ 4194304 ^ 2 * (∑ k ∈ Finset.range 12, T.pr (12 * j + 24 + k) + ∑ k ∈ Finset.range 12, T.pv (12 * j + 24 + k) + ∑ m ∈ Finset.range 12, T.pl (j + 1) m) := by
    linarith
  linarith
end SqCover
