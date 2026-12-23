import SqCover.Table
/-! Soundness of `edge`: the integral of the row mass along an edge. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

/-- a function that is at most `M J` on a window and at most 0 outside -/
theorem int_window {f J : ℝ → ℝ} {a p q b M : ℝ} (h1 : a ≤ p) (h2 : p ≤ q) (h3 : q ≤ b) (hf : ∀ x y, IntervalIntegrable f volume x y)
    (hJ : ∀ x y, IntervalIntegrable J volume x y) (f0 : ∀ y ∈ Ioo a p, f y ≤ 0) (f1 : ∀ y ∈ Ioo p q, f y ≤ M * J y) (f2 : ∀ y ∈ Ioo q b, f y ≤ 0) :
    ∫ y in a..b, f y ≤ M * ∫ y in p..q, J y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf a q) (hf q b), ← intervalIntegral.integral_add_adjacent_intervals (hf a p) (hf p q),
    ← intervalIntegral.integral_const_mul]
  have e0 : ∫ y in a..p, f y ≤ ∫ _ in a..p, (0:ℝ) := intervalIntegral.integral_mono_on_of_le_Ioo h1 (hf _ _) (by simp) f0
  have e1 : ∫ y in p..q, f y ≤ ∫ y in p..q, M * J y := intervalIntegral.integral_mono_on_of_le_Ioo h2 (hf _ _) ((hJ _ _).const_mul _) f1
  have e2 : ∫ y in q..b, f y ≤ ∫ _ in q..b, (0:ℝ) := intervalIntegral.integral_mono_on_of_le_Ioo h3 (hf _ _) (by simp) f2
  simp only [intervalIntegral.integral_zero] at e0 e2
  linarith

theorem natsub_eq {x y : ℕ} (h : (y:ℝ) ≤ x) : ((x - y : ℕ) : ℝ) = x - y := Nat.cast_sub (by exact_mod_cast h)

/-- data of one piece of an edge: the edge stays within `M` of column `i` and leaves it only on the two windows -/
structure Piece (T : Tab) (i v1 v2 p1 p2 r1 r2 : ℕ) (c m M : ℝ) : Prop where
  i1 : 1 ≤ i
  i2 : i + 1 < T.s
  v0 : 0 < v1
  p01 : v1 ≤ p1
  p12 : p1 ≤ p2
  p23 : p2 ≤ v2
  r01 : v1 ≤ r1
  r12 : r1 ≤ r2
  r23 : r2 ≤ v2
  vs : v2 < T.s * 4194304
  M0 : 0 ≤ M
  M1 : M ≤ 4194304
  b0 : ∀ y ∈ Ioo (v1:ℝ) v2, (i:ℝ) * 4194304 - (c + m * y) ≤ M
  b1 : ∀ y ∈ Ioo (v1:ℝ) v2, (c + m * y) - (i + 1) * 4194304 ≤ M
  pa : ∀ y ∈ Ioo (v1:ℝ) p1, c + m * y ≤ (i + 1) * 4194304
  pb : ∀ y ∈ Ioo (p2:ℝ) v2, c + m * y ≤ (i + 1) * 4194304
  ra : ∀ y ∈ Ioo (v1:ℝ) r1, (i:ℝ) * 4194304 ≤ c + m * y
  rb : ∀ y ∈ Ioo (r2:ℝ) v2, (i:ℝ) * 4194304 ≤ c + m * y

/-- the linear part of the integral over a piece -/
theorem piece_main (h : TabOK T) {i v1 v2 : ℕ} (hi : i < T.s) (h12 : v1 ≤ v2) (hv : v2 < T.s * 4194304) (c m : ℝ) :
    ∫ y in (v1:ℝ)..v2, (4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y + ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y)
      = 4194304 * (mAt T i v2 - mAt T i v1 : ℕ) + (c - i * 4194304) * (zAt T i v2 - zAt T i v1 : ℕ) + m / 2 * (fAt T i v2 - fAt T i v1 : ℕ) := by
  have hv1 : v1 < T.s * 4194304 := by omega
  have h12' : (v1:ℝ) ≤ v2 := by exact_mod_cast h12
  have k1 : ∀ i k, (0:ℝ) ≤ (at' T.z T.s k i : ℝ) := fun _ _ => Nat.cast_nonneg _
  rw [intervalIntegral.integral_add ((intervalIntegrable_stp _ _ _ _).const_mul _) (ii_mom _ _ _ _ _ _), intervalIntegral.integral_const_mul]
  have e : ∀ y, ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y = (c - i * 4194304) * stp T.s (T.dens i) y + m / 2 * (2 * y * stp T.s (T.dens i) y) := by intro y; ring
  simp only [e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_stp _ _ _ _).const_mul _) ((ii_mom' _ _ _ _).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← Stp_sub, ← Stp_sub, ← Mom_sub, natsub_eq, natsub_eq, natsub_eq, mAt_eq h hi hv, mAt_eq h hi hv1, zAt_eq h hi hv, zAt_eq h hi hv1,
    fAt_eq h hi hv, fAt_eq h hi hv1]
  · ring
  · rw [fAt_eq h hi hv, fAt_eq h hi hv1]
    have := Mom_sub T.s (T.dens i) v1 v2
    have h2 : 0 ≤ ∫ t in (v1:ℝ)..v2, 2 * t * stp T.s (T.dens i) t := intervalIntegral.integral_nonneg h12' (fun t ht => by
      have : (0:ℝ) ≤ t := le_trans (Nat.cast_nonneg _) ht.1
      have := stp_nonneg (n := T.s) (T.dens_nonneg i) t
      positivity)
    linarith
  · rw [zAt_eq h hi hv, zAt_eq h hi hv1]; exact Stp_mono (T.dens_nonneg i) h12'
  · rw [mAt_eq h hi hv, mAt_eq h hi hv1]; exact Stp_mono (k1 i) h12'

theorem piece_ub (h : TabOK T) {i v1 v2 p1 p2 r1 r2 : ℕ} {c m M : ℝ} (P : Piece T i v1 v2 p1 p2 r1 r2 c m M) :
    ∫ y in (v1:ℝ)..v2, GG T.s T.dens (c + m * y) y ≤ 4194304 * (mAt T i v2 - mAt T i v1 : ℕ) + (c - i * 4194304) * (zAt T i v2 - zAt T i v1 : ℕ)
      + m / 2 * (fAt T i v2 - fAt T i v1 : ℕ)
      + M * ((kAt T true (i + 1) p2 - kAt T true (i + 1) p1 : ℕ) + (kAt T true i r2 - kAt T true i r1 : ℕ)) := by
  obtain ⟨i1, i2, v0, p01, p12, p23, r01, r12, r23, hvs, M0, M1, b0, b1, pa, pb, ra, rb⟩ := P
  have hu : Measurable (fun y : ℝ => c + m * y) := by fun_prop
  have v12 : (v1:ℝ) ≤ v2 := by exact_mod_cast p01.trans (p12.trans p23)
  have p01' : (v1:ℝ) ≤ p1 := by exact_mod_cast p01
  have p12' : (p1:ℝ) ≤ p2 := by exact_mod_cast p12
  have p23' : (p2:ℝ) ≤ v2 := by exact_mod_cast p23
  have r01' : (v1:ℝ) ≤ r1 := by exact_mod_cast r01
  have r12' : (r1:ℝ) ≤ r2 := by exact_mod_cast r12
  have r23' : (r2:ℝ) ≤ v2 := by exact_mod_cast r23
  have hv2 : (v2:ℝ) ≤ T.s * 4194304 := by exact_mod_cast hvs.le
  have hv0 : (0:ℝ) < v1 := by exact_mod_cast v0
  set J1 := stp T.s (fun k => ((at' T.g T.s (i + 1) k - at' T.g T.s (i + 1 - 1) k : ℕ) : ℝ)) with hJ1
  set J0 := stp T.s (fun k => ((at' T.g T.s i k - at' T.g T.s (i - 1) k : ℕ) : ℝ)) with hJ0
  have n1 : ∀ y, 0 ≤ J1 y := stp_nonneg (fun _ => Nat.cast_nonneg _)
  have n0 : ∀ y, 0 ≤ J0 y := stp_nonneg (fun _ => Nat.cast_nonneg _)
  have iJ1 : ∀ x y, IntervalIntegrable J1 volume x y := intervalIntegrable_stp _ _
  have iJ0 : ∀ x y, IntervalIntegrable J0 volume x y := intervalIntegrable_stp _ _
  have iF1 : ∀ x y, IntervalIntegrable (fun y => max 0 (c + m * y - (i + 1) * 4194304) * J1 y) volume x y := fun x y => (iJ1 x y).continuousOn_mul (by fun_prop)
  have iF0 : ∀ x y, IntervalIntegrable (fun y => max 0 (i * 4194304 - (c + m * y)) * J0 y) volume x y := fun x y => (iJ0 x y).continuousOn_mul (by fun_prop)
  have iM : IntervalIntegrable (fun y => 4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y + ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y) volume v1 v2 :=
    ((intervalIntegrable_stp _ _ _ _).const_mul _).add (ii_mom _ _ _ _ _ _)
  have key : ∫ y in (v1:ℝ)..v2, GG T.s T.dens (c + m * y) y ≤ ∫ y in (v1:ℝ)..v2, ((4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y
      + ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y) + (max 0 (c + m * y - (i + 1) * 4194304) * J1 y + max 0 (i * 4194304 - (c + m * y)) * J0 y)) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo v12 (ii_GG hu _ _) (iM.add ((iF1 _ _).add (iF0 _ _)))
    intro y hy
    have y0 : 0 < y := hv0.trans hy.1
    have y1 : y ≤ T.s * 4194304 := hy.2.le.trans hv2
    have := (pwl_row h y0 y1).kink_ub i1 i2 (x := c + m * y) (by have := b0 y hy; linarith) (by have := b1 y hy; linarith)
    refine this.trans (le_of_eq ?_)
    simp only [hJ1, hJ0, stp, y0, y1, and_self, ite_true, Tab.dens, Nat.add_sub_cancel]; ring
  refine key.trans ?_
  rw [intervalIntegral.integral_add iM ((iF1 _ _).add (iF0 _ _)), intervalIntegral.integral_add (iF1 _ _) (iF0 _ _), piece_main h (by omega) (p01.trans (p12.trans p23)) hvs c m]
  have w1 := int_window (M := M) p01' p12' p23' iF1 iJ1 (fun y hy => by rw [max_eq_left (by have := pa y hy; linarith), zero_mul])
    (fun y hy => mul_le_mul_of_nonneg_right (max_le M0 (b1 y ⟨p01'.trans_lt hy.1, hy.2.trans_le p23'⟩)) (n1 y))
    (fun y hy => by rw [max_eq_left (by have := pb y hy; linarith), zero_mul])
  have w0 := int_window (M := M) r01' r12' r23' iF0 iJ0 (fun y hy => by rw [max_eq_left (by have := ra y hy; linarith), zero_mul])
    (fun y hy => mul_le_mul_of_nonneg_right (max_le M0 (b0 y ⟨r01'.trans_lt hy.1, hy.2.trans_le r23'⟩)) (n0 y))
    (fun y hy => by rw [max_eq_left (by have := rb y hy; linarith), zero_mul])
  have k1 : ((kAt T true (i + 1) p2 - kAt T true (i + 1) p1 : ℕ) : ℝ) = ∫ y in (p1:ℝ)..p2, J1 y := by
    rw [natsub_eq] <;> rw [kAt_pos h i2 (by omega), kAt_pos h i2 (by omega)]
    · exact Stp_sub _ _ _ _
    · exact Stp_mono (fun _ => Nat.cast_nonneg _) p12'
  have k0 : ((kAt T true i r2 - kAt T true i r1 : ℕ) : ℝ) = ∫ y in (r1:ℝ)..r2, J0 y := by
    rw [natsub_eq] <;> rw [kAt_pos h (by omega) (by omega), kAt_pos h (by omega) (by omega)]
    · exact Stp_sub _ _ _ _
    · exact Stp_mono (fun _ => Nat.cast_nonneg _) r12'
  rw [k1, k0]; linarith

theorem piece_lb (h : TabOK T) {i v1 v2 p1 p2 r1 r2 : ℕ} {c m M : ℝ} (P : Piece T i v1 v2 p1 p2 r1 r2 c m M) :
    4194304 * (mAt T i v2 - mAt T i v1 : ℕ) + (c - i * 4194304) * (zAt T i v2 - zAt T i v1 : ℕ) + m / 2 * (fAt T i v2 - fAt T i v1 : ℕ)
      - M * ((kAt T false (i + 1) p2 - kAt T false (i + 1) p1 : ℕ) + (kAt T false i r2 - kAt T false i r1 : ℕ))
      ≤ ∫ y in (v1:ℝ)..v2, GG T.s T.dens (c + m * y) y := by
  obtain ⟨i1, i2, v0, p01, p12, p23, r01, r12, r23, hvs, M0, M1, b0, b1, pa, pb, ra, rb⟩ := P
  have hu : Measurable (fun y : ℝ => c + m * y) := by fun_prop
  have v12 : (v1:ℝ) ≤ v2 := by exact_mod_cast p01.trans (p12.trans p23)
  have p01' : (v1:ℝ) ≤ p1 := by exact_mod_cast p01
  have p12' : (p1:ℝ) ≤ p2 := by exact_mod_cast p12
  have p23' : (p2:ℝ) ≤ v2 := by exact_mod_cast p23
  have r01' : (v1:ℝ) ≤ r1 := by exact_mod_cast r01
  have r12' : (r1:ℝ) ≤ r2 := by exact_mod_cast r12
  have r23' : (r2:ℝ) ≤ v2 := by exact_mod_cast r23
  have hv2 : (v2:ℝ) ≤ T.s * 4194304 := by exact_mod_cast hvs.le
  have hv0 : (0:ℝ) < v1 := by exact_mod_cast v0
  set J1 := stp T.s (fun k => ((at' T.g T.s (i + 1 - 1) k - at' T.g T.s (i + 1) k : ℕ) : ℝ)) with hJ1
  set J0 := stp T.s (fun k => ((at' T.g T.s (i - 1) k - at' T.g T.s i k : ℕ) : ℝ)) with hJ0
  have n1 : ∀ y, 0 ≤ J1 y := stp_nonneg (fun _ => Nat.cast_nonneg _)
  have n0 : ∀ y, 0 ≤ J0 y := stp_nonneg (fun _ => Nat.cast_nonneg _)
  have iJ1 : ∀ x y, IntervalIntegrable J1 volume x y := intervalIntegrable_stp _ _
  have iJ0 : ∀ x y, IntervalIntegrable J0 volume x y := intervalIntegrable_stp _ _
  have iF1 : ∀ x y, IntervalIntegrable (fun y => max 0 (c + m * y - (i + 1) * 4194304) * J1 y) volume x y := fun x y => (iJ1 x y).continuousOn_mul (by fun_prop)
  have iF0 : ∀ x y, IntervalIntegrable (fun y => max 0 (i * 4194304 - (c + m * y)) * J0 y) volume x y := fun x y => (iJ0 x y).continuousOn_mul (by fun_prop)
  have iM : IntervalIntegrable (fun y => 4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y + ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y) volume v1 v2 :=
    ((intervalIntegrable_stp _ _ _ _).const_mul _).add (ii_mom _ _ _ _ _ _)
  have key : ∫ y in (v1:ℝ)..v2, ((4194304 * stp T.s (fun k => (at' T.z T.s k i : ℝ)) y
      + ((c - i * 4194304) + m * y) * stp T.s (T.dens i) y) - (max 0 (c + m * y - (i + 1) * 4194304) * J1 y + max 0 (i * 4194304 - (c + m * y)) * J0 y))
      ≤ ∫ y in (v1:ℝ)..v2, GG T.s T.dens (c + m * y) y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo v12 (iM.sub ((iF1 _ _).add (iF0 _ _))) (ii_GG hu _ _)
    intro y hy
    have y0 : 0 < y := hv0.trans hy.1
    have y1 : y ≤ T.s * 4194304 := hy.2.le.trans hv2
    have := (pwl_row h y0 y1).kink_lb i1 i2 (x := c + m * y) (by have := b0 y hy; linarith) (by have := b1 y hy; linarith)
    refine le_trans (le_of_eq ?_) this
    simp only [hJ1, hJ0, stp, y0, y1, and_self, ite_true, Tab.dens, Nat.add_sub_cancel]; ring
  refine le_trans ?_ key
  rw [intervalIntegral.integral_sub iM ((iF1 _ _).add (iF0 _ _)), intervalIntegral.integral_add (iF1 _ _) (iF0 _ _), piece_main h (by omega) (p01.trans (p12.trans p23)) hvs c m]
  have w1 := int_window (M := M) p01' p12' p23' iF1 iJ1 (fun y hy => by rw [max_eq_left (by have := pa y hy; linarith), zero_mul])
    (fun y hy => mul_le_mul_of_nonneg_right (max_le M0 (b1 y ⟨p01'.trans_lt hy.1, hy.2.trans_le p23'⟩)) (n1 y))
    (fun y hy => by rw [max_eq_left (by have := pb y hy; linarith), zero_mul])
  have w0 := int_window (M := M) r01' r12' r23' iF0 iJ0 (fun y hy => by rw [max_eq_left (by have := ra y hy; linarith), zero_mul])
    (fun y hy => mul_le_mul_of_nonneg_right (max_le M0 (b0 y ⟨r01'.trans_lt hy.1, hy.2.trans_le r23'⟩)) (n0 y))
    (fun y hy => by rw [max_eq_left (by have := rb y hy; linarith), zero_mul])
  have k1 : ((kAt T false (i + 1) p2 - kAt T false (i + 1) p1 : ℕ) : ℝ) = ∫ y in (p1:ℝ)..p2, J1 y := by
    rw [natsub_eq] <;> rw [kAt_neg h i2 (by omega), kAt_neg h i2 (by omega)]
    · exact Stp_sub _ _ _ _
    · exact Stp_mono (fun _ => Nat.cast_nonneg _) p12'
  have k0 : ((kAt T false i r2 - kAt T false i r1 : ℕ) : ℝ) = ∫ y in (r1:ℝ)..r2, J0 y := by
    rw [natsub_eq] <;> rw [kAt_neg h (by omega) (by omega), kAt_neg h (by omega) (by omega)]
    · exact Stp_sub _ _ _ _
    · exact Stp_mono (fun _ => Nat.cast_nonneg _) r12'
  rw [k1, k0]; linarith
end SqCover
