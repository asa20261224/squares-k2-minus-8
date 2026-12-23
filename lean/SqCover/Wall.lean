import SqCover.StripMain
import SqCover.Unit
import SqWall.Skip
/-! The squares near the bottom wall of the periodic pattern, up to one period: the search proves them, except for the almost upright squares of
the periodic part, for which `strip_place` is used. -/
namespace SqCover
open MeasureTheory Set

theorem corner_dist {s x2 y2 X Y dL dB : ℝ} (h1 : |x2 + s * y2 - s * Y - X| ≤ dL) (h2 : |y2 - s * x2 + s * X - Y| ≤ dB) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |x2 - X| ≤ dL + dB ∧ |y2 - Y| ≤ dL + dB := by
  have a0 := (abs_nonneg _).trans h1
  have b0 := (abs_nonneg _).trans h2
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  rw [abs_le] at h1 h2
  have c1 := mul_nonneg hs (add_nonneg a0 b0)
  have c2 := mul_nonneg (sub_nonneg.2 s1) b0
  have c3 := mul_nonneg (sub_nonneg.2 s1) a0
  constructor <;> rw [abs_le] <;> constructor
  · by_contra h; push Not at h
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h2.2), mul_nonneg hs (by linarith : 0 ≤ -(dL + dB) - (x2 - X))]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h2.1), mul_nonneg hs (by linarith : 0 ≤ x2 - X - (dL + dB))]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h1.1), mul_nonneg hs (by linarith : 0 ≤ -(dL + dB) - (y2 - Y))]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg s0 (sub_nonneg.2 h1.2), mul_nonneg hs (by linarith : 0 ≤ y2 - Y - (dL + dB))]

theorem Dir.d2 {τ d : ℝ} (D : Dir τ d) : d ^ 2 * (1 + τ ^ 2) = (12 * 4194304) ^ 2 := by
  have hsq := ell_sq τ
  have hp : (1 + τ ^ 2) ≠ 0 := by positivity
  rw [D.hd] at hsq
  have : (1 + τ ^ 2) * (d ^ 2 * (1 + τ ^ 2)) = (1 + τ ^ 2) * (12 * 4194304) ^ 2 := by linear_combination hsq
  exact mul_left_cancel₀ hp this

/-- the bound for `12 sin θ` that `skipP` uses -/
theorem e_box {τ d : ℝ} (D : Dir τ d) {t : ℕ} (h : 16777216 * τ ≤ t) : τ * d ≤ ((t * V * nu t / (V * V + t * t) + 1 : ℕ) : ℝ) := by
  have t0 := D.t0; have e0 := D.e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = t / 16777216 := ⟨_, rfl⟩
  have hσt : (t:ℝ) = 16777216 * σ := by rw [hσ]; ring
  have h1 : τ ≤ σ := by rw [hσ, le_div_iff₀ (by norm_num)]; linarith
  have hnu := ell_le_nu t
  rw [← hσ] at hnu
  have σ0 : 0 < σ := t0.trans_le h1
  have hp : 0 < 1 + σ ^ 2 := by positivity
  have hel : 0 < ell σ := by have := ell_pos σ; linarith
  -- monotonicity of the sine
  have k1 : τ * d * (1 + σ ^ 2) ≤ σ * ell σ := by
    by_contra hc; push Not at hc
    have h2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
    have h3 := D.d2
    have h4 := ell_sq σ
    have h5 : (σ * ell σ) ^ 2 = σ ^ 2 * ((12 * 4194304) ^ 2 * (1 + σ ^ 2)) := by rw [mul_pow, h4]
    have h6 : (τ * d * (1 + σ ^ 2)) ^ 2 * (1 + τ ^ 2) = τ ^ 2 * (12 * 4194304) ^ 2 * (1 + σ ^ 2) ^ 2 := by rw [← h3]; ring
    have h7 : (σ * ell σ) ^ 2 * (1 + τ ^ 2) < (τ * d * (1 + σ ^ 2)) ^ 2 * (1 + τ ^ 2) := mul_lt_mul_of_pos_right h2 (by positivity)
    rw [h6, h5] at h7
    have h8 : τ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ t0.le h1 2
    have h9 : 0 ≤ (σ ^ 2 - τ ^ 2) * ((12 * 4194304) ^ 2 * (1 + σ ^ 2)) := mul_nonneg (sub_nonneg.2 h8) (by positivity)
    nlinarith
  have k2 : τ * d ≤ ((t * V * nu t : ℕ) : ℝ) / ((V * V + t * t : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by push_cast; positivity)]
    push_cast
    rw [hσt]
    nlinarith [mul_le_mul_of_nonneg_left hnu σ0.le]
  have k3 := Nat.lt_div_mul_add (a := t * V * nu t) (b := V * V + t * t) (by positivity)
  refine k2.trans ?_
  rw [div_le_iff₀ (by push_cast; positivity)]
  have k4 : t * V * nu t ≤ (t * V * nu t / (V * V + t * t) + 1) * (V * V + t * t) := by rw [Nat.add_mul, Nat.one_mul]; exact k3.le
  exact_mod_cast k4

/-- `12 (1 - cos θ) ≤ 6 tan² θ` -/
theorem eta_le {τ d : ℝ} (D : Dir τ d) : 12 - d / 4194304 ≤ 6 * τ ^ 2 := by
  have t0 := D.t0; have t1 := D.t1; have h3 := D.d2; have e0 := D.e0
  have hd : 0 < d := by have := D.ed; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = d / 4194304 := ⟨_, rfl⟩
  have hw' : d = 4194304 * w := by rw [hw]; ring
  rw [← hw]
  rw [hw'] at h3 hd
  have w0 : 0 < w := by linarith
  have h4 : w ^ 2 * (1 + τ ^ 2) = 144 := by nlinarith
  by_contra hc; push Not at hc
  have h5 : w < 12 - 6 * τ ^ 2 := by linarith
  have h6 := pow_lt_pow_left₀ h5 w0.le two_ne_zero
  have h7 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h8 : τ ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg h7 h7) (sub_nonneg.2 h8), mul_pos (sub_pos.2 h6) (by positivity : 0 < 1 + τ ^ 2)]

/-- the squares close to the wall and to the corner -/
def Wall (T : Tab) : Prop := ∀ (c : ℝ × ℝ) (τ d : ℝ), Dir τ d → 24 * 4194304 ≤ c.1 - (d + τ * d) / 2 → 24 * 4194304 ≤ c.2 - (d + τ * d) / 2 →
  c.1 - (d + τ * d) / 2 < 180 * 4194304 → c.2 - (d + τ * d) / 2 < 167 * 4194304 → 144 * T.sc * 4194304 ^ 2 ≤ T.mass (std c τ)

variable {T : Tab}

set_option maxHeartbeats 1000000 in
/-- the skipped boxes -/
theorem skip_sound (h : TabOK T) (P : Per T) (S : ∀ j ≤ 11, ∃ κ σ bh bh' sh, StripRow T j κ σ bh bh' sh) {C : Chart} (hJ : C.ty = false → 1 ≤ C.J')
    {B : Box} {p : Pos} (hk : skipP C B (geo C B) = true) (hB : B.Has p) (hC : C.Valid p) {x2 y2 d : ℝ} (hα : C.α p = x2 + p.s * y2) (hβ : C.β p = y2 - p.s * x2)
    (D : Dir p.s d) (y0 : 24 * 4194304 ≤ y2) (y1 : y2 < 167 * 4194304) (x1 : x2 - p.s * d < 180 * 4194304) :
    144 * T.sc * 4194304 ^ 2 ≤ T.mass (C.sq p) := by
  obtain ⟨s, s0, s1, hs⟩ := exists_mix hB.t0 hB.t1
  have hA : B.At p s := ⟨hB, s0, s1, hs⟩
  have t0 := D.t0; have t1 := D.t1; have e0 := D.e0; have d12 := D.d12; have hd := D.hd
  have hp : 0 < 1 + p.s ^ 2 := by positivity
  generalize geo C B = G at *
  have r1 := dX_sound (C := C) hA 0 0 G.x2 G.y2
  have r2 := dY_sound (C := C) hA 0 0 G.x2 G.y2
  have m0 : mix s ((0:ℕ):ℝ) ((0:ℕ):ℝ) = 0 := by unfold mix; simp
  rw [m0, add_zero, hα] at r1
  rw [m0, add_zero, hβ] at r2
  obtain ⟨dx, dy⟩ := corner_dist r1 r2 t0.le t1
  have hts : 16777216 * p.s ≤ B.t1 := by have := hB.t1; unfold Pos.s; linarith
  have he := e_box D hts
  unfold skipP at hk
  generalize hr : dX C B 0 0 G.x2 G.y2 + dY C B 0 0 G.x2 G.y2 = r at *
  generalize B.t1 * V * nu B.t1 / (V * V + B.t1 * B.t1) + 1 = e at *
  have hr' : ((dX C B 0 0 G.x2 G.y2 : ℕ) : ℝ) + ((dY C B 0 0 G.x2 G.y2 : ℕ) : ℝ) = r := by rw [← hr]; push_cast; ring
  rw [hr'] at dx dy
  rw [abs_le] at dx dy
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  have eC : (cP : ℕ) = 167 * 4194304 := rfl
  have eX : (xP : ℕ) = 180 * 4194304 := rfl
  have eL : (lP : ℕ) = 2097152 := rfl
  rcases hk with (hk | hk) | ⟨⟨k1, k2⟩, k3⟩
  · rw [eC] at hk
    have : (167 * 4194304 : ℝ) + r ≤ G.y2 := by exact_mod_cast hk
    linarith [dy.1]
  · rw [eX] at hk
    have : (180 * 4194304 : ℝ) + r + e ≤ G.x2 := by exact_mod_cast hk
    linarith [dx.1]
  · rw [eC] at k2
    have k2 : (167 * 4194304 : ℝ) + r + e ≤ G.x2 := by exact_mod_cast k2
    have ht : 1100 * p.s ≤ 1 := by
      have : (B.t1 : ℝ) ≤ 15252 := by exact_mod_cast k1
      linarith
    have x0 : 167 * 4194304 ≤ x2 - p.s * d := by linarith [dx.1]
    -- the row
    obtain ⟨j, δ, hj, hy, δ0, δ1, hw⟩ : ∃ (j : ℕ) (δ : ℝ), j ≤ 11 ∧ y2 = 4194304 * (12 * j + 24 + δ) ∧ -(p.s / 2) ≤ δ ∧ δ ≤ 1 / 2 ∧ (j = 0 → 0 ≤ δ) := by
      have eY : ((ci C.J' * U : ℕ) : ℝ) = C.Y := rfl
      have eY' : C.Y = (12 * C.J' + 24) * 4194304 := by unfold Chart.Y ci; push_cast; ring
      cases ty : C.ty with
      | true =>
        simp only [ty, ite_true, decide_eq_true_eq] at k3
        rw [eL] at k3
        have k3 : (B.b1 : ℝ) + r ≤ G.x2 + 2097152 := by exact_mod_cast k3
        have hb := hB.b1
        have hβ' : C.Y - p.s * p.b = y2 - p.s * x2 := by rw [← hβ]; unfold Chart.β; simp [ty]
        have v := hC.y2 ty
        rw [hα] at v
        have hu := D.hu
        have lo : C.Y - p.s * 2097152 ≤ y2 := by nlinarith [mul_nonneg t0.le (by linarith [dx.1] : 0 ≤ x2 + 2097152 - p.b)]
        have hi : y2 ≤ C.Y + (12 * 4194304 - d) := by
          have v' := mul_le_mul_of_nonneg_left v t0.le
          have : (1 + p.s ^ 2) * (y2 - C.Y - (12 * 4194304 - d)) ≤ 0 := by nlinarith
          by_contra hc; push Not at hc
          nlinarith [mul_pos hp (by linarith : 0 < y2 - C.Y - (12 * 4194304 - d))]
        have hη := eta_le D
        have hη' : 12 * 4194304 - d ≤ 4194304 * (1 / 2) := by
          have : 6 * p.s ^ 2 ≤ 1 / 2 := by nlinarith
          have : d / 4194304 * 4194304 = d := by ring
          linarith
        refine ⟨C.J', (y2 - C.Y) / 4194304, ?_, by rw [eY']; ring, ?_, ?_, fun h0 => ?_⟩
        · have : (12:ℝ) * C.J' + 24 < 168 := by rw [eY'] at lo; linarith
          have : 12 * C.J' + 24 < 168 := by exact_mod_cast this
          omega
        · rw [le_div_iff₀ (by norm_num)]; linarith
        · rw [div_le_iff₀ (by norm_num)]; linarith
        · apply div_nonneg _ (by norm_num)
          rw [eY', h0]; push_cast; linarith
      | false =>
        simp only [ty, Bool.false_eq_true, ite_false, decide_eq_true_eq] at k3
        rw [eL, show (12 * U : ℕ) = 12 * 4194304 from rfl] at k3
        have k3 : (G.y2 : ℝ) + r + 12 * 4194304 ≤ C.Y + 2097152 := by rw [← eY]; exact_mod_cast k3
        have v := hC.y4 ty
        rw [hα, hβ, hd] at v
        have lo : C.Y - 12 * 4194304 ≤ y2 := by
          by_contra hc; push Not at hc
          linarith [mul_pos hp (by linarith : 0 < C.Y - 12 * 4194304 - y2), mul_nonneg hp.le (sub_nonneg.2 d12)]
        obtain ⟨j, ej⟩ : ∃ j, C.J' = j + 1 := ⟨C.J' - 1, by have := hJ ty; omega⟩
        have eJ : (C.J' : ℝ) = j + 1 := by rw [ej]; push_cast; ring
        rw [eJ] at eY'
        have y5 : y2 = 4194304 * (12 * j + 24 + (y2 - (C.Y - 12 * 4194304)) / 4194304) := by rw [eY']; ring
        have y6 : 0 ≤ (y2 - (C.Y - 12 * 4194304)) / 4194304 := div_nonneg (by linarith) (by norm_num)
        refine ⟨j, (y2 - (C.Y - 12 * 4194304)) / 4194304, ?_, y5, by linarith, ?_, fun _ => y6⟩
        · have : (12:ℝ) * j + 24 < 167 := by rw [eY'] at lo; linarith
          have : 12 * j + 24 < 167 := by exact_mod_cast this
          omega
        · rw [div_le_iff₀ (by norm_num)]; linarith [dy.2]
    -- the column
    obtain ⟨i, i0, i1⟩ := exists_floor (x := x2 - p.s * d) (by linarith)
    obtain ⟨κ, σ, bh, bh', sh, SR⟩ := S j hj
    have H : Place p.s d x2 y2 i j ((x2 - p.s * d) / 4194304 - i) (12 - d / 4194304) δ := by
      refine ⟨D, ht, by ring, by ring, hy, ?_, eta_le D, ?_, ?_, ?_, ?_, δ0, δ1, hj⟩
      · rw [sub_nonneg, div_le_iff₀ (by norm_num)]; exact d12
      · rw [sub_nonneg, le_div_iff₀ (by norm_num)]; exact i0
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; linarith
      · have := lt_of_cells (i := 167) (k := i + 1) (by push_cast; linarith); omega
      · exact lt_of_cells (i := i) (k := 180) (by push_cast; linarith)
    have := strip_place h P H SR hw
    unfold Chart.sq
    rw [hα, hβ]
    exact this

theorem wall_of_tests (h : TabOK T) (P : Per T) (S : ∀ j ≤ 11, ∃ κ σ bh bh' sh, StripRow T j κ σ bh bh' sh) {n : ℕ}
    (hc : ∀ J < 14, ∀ J' < 13, checkCell T ruleP n J J' = true) : Wall T := by
  intro c τ d D b1 b2 b3 b4
  have e0 := D.e0; have ed := D.ed; have d12 := D.d12
  obtain ⟨C, p, c1, c2, c3, c4, v, w, hα, hβ, hs, hsq⟩ := chart_of 14 13 D b1 b2 (by push_cast; linarith) (by push_cast; linarith)
  rw [← hsq]
  rw [← hs] at hα hβ D b1 b2 b3 b4
  refine search_sound (R := ruleP) (P := fun p => ∀ x2 y2 : ℝ, C.α p = x2 + p.s * y2 → C.β p = y2 - p.s * x2 → Dir p.s d → 24 * 4194304 ≤ y2 → y2 < 167 * 4194304 →
      x2 - p.s * d < 180 * 4194304 → 144 * T.sc * 4194304 ^ 2 ≤ T.mass (C.sq p)) (fun B c p e hf hB hC _ _ _ _ _ _ _ _ => bound_sound h e hf hB hC)
    (fun B p hk hB hC x2 y2 a1 a2 a3 a4 a5 a6 => skip_sound h P S c4 hk hB hC a1 a2 a3 a4 a5 a6) n (startBox C) (checkCell_sound (hc _ c1 _ c2) c3 c4) p w v
    _ _ hα hβ D b2 b4 (by linarith)
end SqCover
