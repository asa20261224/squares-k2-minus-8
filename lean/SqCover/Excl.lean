import SqCover.Chart
/-! The tests `exclX` and `exclY` reject only boxes that contain no square of the chart. -/
namespace SqCover
open Real

theorem lam_self_mix_le (t0 t1 : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mix s (lam t0 t0 (isq (V * V + t0 * t0))) (lam t1 t0 (isq (V * V + t0 * t0))) ≤ ell (mix s t0 t1 / 16777216) := lam_mix_le t0 t1 t0 h0 h1

/-- an affine function below two bounds at the ends of an interval lies below their interpolation -/
theorem aff_lt {s t t0 t1 c d e0 e1 : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ht : t = mix s t0 t1) (hx : c + d * t0 < e0) (hy : c + d * t1 < e1) :
    c + d * t < mix s e0 e1 := by
  subst ht
  unfold mix
  rcases eq_or_lt_of_le h0 with rfl | h
  · linarith
  · nlinarith [mul_pos h (sub_pos.2 hy), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hx).le]
theorem aff_lt' {s t t0 t1 c d e : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ht : t = mix s t0 t1) (hx : c + d * t0 < e) (hy : c + d * t1 < e) :
    c + d * t < e := by
  have := aff_lt h0 h1 ht hx hy
  have e : mix s e e = e := by unfold mix; ring
  rwa [e] at this

theorem sub_le_natsub (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  have : m ≤ (m - n) + n := by omega
  have : (m : ℝ) ≤ ((m - n : ℕ) : ℝ) + n := by exact_mod_cast this
  linarith

/-- `t² (b - x)` between its values with truncated subtraction -/
theorem sq_mul_ge {t : ℝ} {t0 t1 b x : ℕ} (h0 : (t0 : ℝ) ≤ t) (h1 : t ≤ t1) :
    (t0 * t0 * (b - x) : ℕ) - (t1 * t1 * (x - b) : ℕ) ≤ t * t * ((b : ℝ) - x) := by
  have ht0 : (0:ℝ) ≤ t0 := Nat.cast_nonneg _
  rcases le_total b x with h | h
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [Nat.cast_sub h]
    have : (b:ℝ) ≤ x := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ (t1:ℝ) + t)) (sub_nonneg.2 this)]
  · rw [Nat.sub_eq_zero_of_le h]; push_cast [Nat.cast_sub h]
    have : (x:ℝ) ≤ b := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (by linarith : 0 ≤ (t0:ℝ) + t)) (sub_nonneg.2 this)]

theorem sq_mul_le {t : ℝ} {t0 t1 b x : ℕ} (h0 : (t0 : ℝ) ≤ t) (h1 : t ≤ t1) :
    t * t * ((b : ℝ) - x) ≤ (t1 * t1 * (b - x) : ℕ) - (t0 * t0 * (x - b) : ℕ) := by
  have := sq_mul_ge (b := x) (x := b) h0 h1
  linarith

set_option maxHeartbeats 1000000 in
theorem exclX_sound {C : Chart} {B : Box} {p : Pos} (hx : exclX C B = true) (hB : B.Has p) (hC : C.Valid p) : False := by
  obtain ⟨a0, a1, b0, b1, t0, t1⟩ := hB
  obtain ⟨T0, T1, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4⟩ := hC
  clear y0 y1 y2 y3 y4
  obtain ⟨tx, J, ty, J'⟩ := C
  obtain ⟨A0, A1, B0, B1, t0', t1'⟩ := B
  obtain ⟨a, b, t⟩ := p
  simp only at a0 a1 b0 b1 t0 t1 T0 T1
  have htt : t0' ≤ t1' := by exact_mod_cast t0.trans t1
  obtain ⟨s, s0, s1, ht⟩ := exists_mix t0 t1
  have hl := lam_self_mix_le t0' t1' s0 s1
  have hn := ell_le_nu_mix t0' t1' s0 s1
  have hm := mu_mix_le htt s0 s1
  have hn1 := ell_le_nu_of_le T0 t1
  have hl12 := ell_pos (t / 16777216)
  rw [← ht] at hl hn hm
  simp only [Pos.s] at x0 x1 x2 x3 x4
  generalize ell (t / 16777216) = ℓ at *
  generalize ust (t / 16777216) = u at *
  have q0 := sub_le_natsub V t0'
  have q1 := sub_le_natsub V t1'
  have hN1 : (0:ℝ) ≤ nu t1' := Nat.cast_nonneg _
  cases tx <;> cases ty <;>
    simp only [exclX, Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Qp, Qm, Chart.x₀, Chart.y₀,
      Chart.α, Chart.β, Chart.X, Chart.Y, forall_true_left, false_implies, reduceCtorEq, Pos.s] at hx x0 x1 x2 x3 x4 <;>
    generalize ci J = j at * <;> generalize ci J' = j' at * <;> generalize lam t0' t0' (isq (V * V + t0' * t0')) = L0 at * <;>
    generalize lam t1' t0' (isq (V * V + t0' * t0')) = L1 at * <;> generalize nu t0' = N0 at * <;> generalize nu t1' = N1 at * <;>
    generalize mu t0' = M0 at * <;> generalize mu t1' = M1 at *
  · clear x0 x1 x2 hl hn hm
    push_cast at x3 x4
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> replace h := Nat.cast_lt (α := ℝ).2 h <;> replace h' := Nat.cast_lt (α := ℝ).2 h' <;> push_cast at h h'
    · have := aff_lt' (c := 16777216 * (j * 4194304) - 16777216 * A0) (d := B1 - j' * 4194304) (e := 0) s0 s1 ht (by linarith) (by linarith)
      have hb := mul_nonneg T0 (sub_nonneg.2 b1)
      linarith
    · have g0 := mul_le_mul_of_nonneg_left q0 hN1
      have g1 := mul_le_mul_of_nonneg_left q1 hN1
      push_cast at g0 g1
      have := aff_lt' (c := 16777216 * A1 - 16777216 * (j * 4194304) + N1 * 16777216) (d := j' * 4194304 - N1 - B0) (e := 0) s0 s1 ht (by linarith) (by linarith)
      have hb := mul_nonneg T0 (sub_nonneg.2 b0)
      have hc := mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 T1)
      linarith
  · clear x0 x1 x2 hl hn hm
    push_cast at x3 x4
    rcases hx with h | h <;> replace h := Nat.cast_lt (α := ℝ).2 h
    · have k := sq_mul_ge (b := B0) (x := j * U) t0 t1
      push_cast at h k
      have hb := mul_nonneg (mul_nonneg T0 T0) (sub_nonneg.2 b0)
      linarith
    · have k := sq_mul_le (b := B1) (x := j * U) t0 t1
      push_cast at h k q0
      have hb := mul_nonneg (mul_nonneg T0 T0) (sub_nonneg.2 b1)
      have hc := mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 T1)
      have hd := mul_nonneg hN1 (sub_nonneg.2 q0)
      have he := mul_nonneg hN1 (sub_nonneg.2 t0)
      linarith
  · clear x3 x4 hn1 q0 q1
    rcases hx with ⟨⟨⟨h, -⟩, h'⟩, -⟩ | ⟨⟨⟨-, h⟩, -⟩, h'⟩
    · by_cases hJ : J = 0
      · have x0 := x0 hJ
        simp only [hJ, ite_true] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' x0
        have := aff_lt (c := A1 - B0) (d := 6 * 4194304 / 16777216) (e0 := L0)
          (e1 := L1) s0 s1 ht (by linarith) (by linarith)
        linarith
      · simp only [hJ, ite_false] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' x1
        have := aff_lt' (c := A1 - B0) (d := 6 * 4194304 / 16777216) (e := 0) s0 s1 ht (by linarith) (by linarith)
        linarith
    · replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
      push_cast at h h' x2
      have := aff_lt (c := B1 - A0) (d := 6 * 4194304 / 16777216) (e0 := (M0 : ℝ) - N0) (e1 := (M1 : ℝ) - N1) s0 s1 ht (by linarith) (by linarith)
      unfold mix at this hn hm
      linarith
  · clear x3 x4 hn1 q0 q1
    rcases hx with ⟨⟨⟨-, h⟩, -⟩, h'⟩ | ⟨⟨⟨h, -⟩, h'⟩, -⟩
    · have hb := mul_nonneg T0 (sub_nonneg.2 b1)
      by_cases hJ : J = 0
      · have x0 := x0 hJ
        simp only [hJ, ite_true] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' x0
        have := aff_lt (c := A1 - j' * 4194304) (d := (B1 - j * 4194304) / 16777216) (e0 := L0)
          (e1 := L1) s0 s1 ht (by linarith) (by linarith)
        linarith
      · simp only [hJ, ite_false] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' x1
        have := aff_lt' (c := A1 - j' * 4194304) (d := (B1 - j * 4194304) / 16777216) (e := 0) s0 s1 ht (by linarith) (by linarith)
        linarith
    · have hb := mul_nonneg T0 (sub_nonneg.2 b0)
      replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
      push_cast at h h' x2
      have := aff_lt (c := j' * 4194304 - A0) (d := (j * 4194304 + 12 * 4194304 - B0) / 16777216) (e0 := (M0 : ℝ) - N0) (e1 := (M1 : ℝ) - N1)
        s0 s1 ht (by linarith) (by linarith)
      unfold mix at this hn hm
      linarith

set_option maxHeartbeats 1000000 in
theorem exclY_sound {C : Chart} {B : Box} {p : Pos} (hy : exclY C B = true) (hB : B.Has p) (hC : C.Valid p) : False := by
  obtain ⟨a0, a1, b0, b1, t0, t1⟩ := hB
  obtain ⟨T0, T1, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4⟩ := hC
  clear x0 x1 x2 x3 x4
  obtain ⟨tx, J, ty, J'⟩ := C
  obtain ⟨A0, A1, B0, B1, t0', t1'⟩ := B
  obtain ⟨a, b, t⟩ := p
  simp only at a0 a1 b0 b1 t0 t1 T0 T1
  have htt : t0' ≤ t1' := by exact_mod_cast t0.trans t1
  obtain ⟨s, s0, s1, ht⟩ := exists_mix t0 t1
  have hn := ell_le_nu_mix t0' t1' s0 s1
  have hm := mu_mix_le htt s0 s1
  have hn1 := ell_le_nu_of_le T0 t1
  have hl12 := ell_pos (t / 16777216)
  rw [← ht] at hn hm
  simp only [Pos.s] at y0 y1 y2 y3 y4
  generalize ell (t / 16777216) = ℓ at *
  generalize ust (t / 16777216) = u at *
  cases tx <;> cases ty <;>
    simp only [exclY, Bool.false_eq_true, ite_true, ite_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Pp, Chart.x₀, Chart.y₀,
      Chart.α, Chart.β, Chart.X, Chart.Y, forall_true_left, false_implies, reduceCtorEq, Pos.s] at hy y0 y1 y2 y3 y4 <;>
    generalize ci J = j at * <;> generalize hj' : ci J' = j' at * <;> generalize nu t0' = N0 at * <;> generalize nu t1' = N1 at * <;>
    generalize mu t0' = M0 at * <;> generalize mu t1' = M1 at *
  · clear y0 y1 y2 hm hn1
    push_cast at y3 y4
    rcases hy with ⟨h, h'⟩ | ⟨h, h'⟩ <;> replace h := Nat.cast_lt (α := ℝ).2 h <;> replace h' := Nat.cast_lt (α := ℝ).2 h' <;> push_cast at h h'
    · have hb := mul_nonneg T0 (sub_nonneg.2 a0)
      have hc := mul_nonneg T0 (sub_nonneg.2 hl12)
      have := aff_lt' (c := j' * 4194304 - B0) (d := (j * 4194304 - A0 - 12 * 4194304) / 16777216) (e := 0) s0 s1 ht (by linarith) (by linarith)
      linarith
    · have hb := mul_nonneg T0 (sub_nonneg.2 a1)
      have := aff_lt (c := B1 - j' * 4194304) (d := (A1 - j * 4194304) / 16777216) (e0 := - (N0 : ℝ)) (e1 := - (N1 : ℝ)) s0 s1 ht (by linarith) (by linarith)
      unfold mix at this hn
      linarith
  · clear y3 y4 hn1
    rcases hy with ⟨⟨⟨-, h⟩, -⟩, h'⟩ | ⟨⟨⟨h, -⟩, h'⟩, -⟩
    · by_cases hJ : J' = 0
      · have y0 := y0 hJ
        simp only [hJ, ite_true] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' y0
        have := aff_lt' (c := A1 - B0) (d := 6 * 4194304 / 16777216) (e := 0) s0 s1 ht (by linarith) (by linarith)
        linarith
      · simp only [hJ, ite_false] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' y1
        have := aff_lt (c := A1 - B0) (d := 6 * 4194304 / 16777216) (e0 := - (N0 : ℝ)) (e1 := - (N1 : ℝ)) s0 s1 ht (by linarith) (by linarith)
        unfold mix at this hn
        linarith
    · replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
      push_cast at h h' y2
      have := aff_lt (c := B1 - A0) (d := 6 * 4194304 / 16777216) (e0 := (M0 : ℝ)) (e1 := (M1 : ℝ)) s0 s1 ht (by linarith) (by linarith)
      linarith
  · clear y0 y1 y2 hm hn
    push_cast at y3 y4
    rcases hy with h | h <;> replace h := Nat.cast_lt (α := ℝ).2 h
    · have k := sq_mul_ge (b := A0) (x := j' * U) t0 t1
      push_cast at h k
      have hb := mul_nonneg (mul_nonneg T0 T0) (sub_nonneg.2 a0)
      have hc := mul_nonneg T0 (sub_nonneg.2 hl12)
      linarith
    · have k := sq_mul_le (b := A1) (x := j' * U) t0 t1
      push_cast at h k
      have hb := mul_nonneg (mul_nonneg T0 T0) (sub_nonneg.2 a1)
      linarith
  · clear y3 y4 hn1
    rcases hy with ⟨⟨⟨-, h⟩, -⟩, h'⟩ | ⟨⟨⟨h, -⟩, h'⟩, -⟩
    · have hb := mul_nonneg T0 (sub_nonneg.2 a1)
      by_cases hJ : J' = 0
      · have y0 := y0 hJ
        simp only [hJ, ite_true] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' y0
        have := aff_lt' (c := j * 4194304 - B0) (d := (A1 - j' * 4194304) / 16777216) (e := 0) s0 s1 ht (by linarith) (by linarith)
        linarith
      · simp only [hJ, ite_false] at h h'
        replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
        push_cast at h h' y1
        have := aff_lt (c := j * 4194304 - B0) (d := (A1 - j' * 4194304) / 16777216) (e0 := - (N0 : ℝ)) (e1 := - (N1 : ℝ)) s0 s1 ht (by linarith) (by linarith)
        unfold mix at this hn
        linarith
    · have hb := mul_nonneg T0 (sub_nonneg.2 a0)
      replace h := Nat.cast_lt (α := ℝ).2 h; replace h' := Nat.cast_lt (α := ℝ).2 h'
      push_cast at h h' y2
      have := aff_lt (c := B1 - j * 4194304) (d := (j' * 4194304 + 12 * 4194304 - A0) / 16777216) (e0 := (M0 : ℝ)) (e1 := (M1 : ℝ)) s0 s1 ht (by linarith) (by linarith)
      linarith
end SqCover
