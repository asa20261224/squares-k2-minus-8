import SqCheck.Checker
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Cast.Order.Field
/-! Bounds for the side `ℓ = 12 √(1+τ²)` and the step `u = 12 τ/(1+√(1+τ²))` of a square with slope `τ`, in units of `1/U` cell. -/
namespace SqCover
open Real

/-- length of the vertical and horizontal chords through the middle of a unit square with slope `τ` -/
noncomputable def ell (τ : ℝ) : ℝ := 12 * 4194304 * √(1 + τ ^ 2)
/-- `12 tan(θ/2)` for `τ = tan θ` -/
noncomputable def ust (τ : ℝ) : ℝ := 12 * 4194304 * (τ / (1 + √(1 + τ ^ 2)))

theorem ell_eq (τ : ℝ) : ell τ = 12 * 4194304 + τ * ust τ := by
  unfold ell ust
  have h0 : 0 ≤ √(1 + τ ^ 2) := sqrt_nonneg _
  have h1 : √(1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := sq_sqrt (by positivity)
  generalize √(1 + τ ^ 2) = r at *
  have : 1 + r ≠ 0 := by positivity
  field_simp
  nlinarith

theorem ell_pos (τ : ℝ) : 12 * 4194304 ≤ ell τ := by
  have : 1 ≤ √(1 + τ ^ 2) := by rw [one_le_sqrt]; nlinarith [sq_nonneg τ]
  unfold ell; linarith

theorem ell_sq (τ : ℝ) : ell τ ^ 2 = (12 * 4194304) ^ 2 * (1 + τ ^ 2) := by
  unfold ell; rw [mul_pow, sq_sqrt (by positivity)]

theorem ust_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ ust τ := by unfold ust; positivity

theorem sqrt_le_isq (n : ℕ) : √(n : ℝ) ≤ isq n := by
  rw [sqrt_le_left (by positivity)]
  have := Nat.lt_succ_sqrt n
  unfold isq
  exact_mod_cast (by nlinarith : n ≤ (Nat.sqrt n + 1) ^ 2)

theorem sqrt_scale (t : ℝ) : √(16777216 * 16777216 + t * t) = 16777216 * √(1 + (t / 16777216) ^ 2) := by
  rw [show (16777216 * 16777216 + t * t : ℝ) = 16777216 ^ 2 * (1 + (t / 16777216) ^ 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]

/-- a point of the segment from `x` to `y` -/
def mix (s x y : ℝ) : ℝ := (1 - s) * x + s * y

theorem mix_le {s x y m : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : x ≤ m) (hy : y ≤ m) : mix s x y ≤ m := by
  unfold mix; nlinarith [mul_nonneg h0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx)]
theorem le_mix {s x y m : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : m ≤ x) (hy : m ≤ y) : m ≤ mix s x y := by
  unfold mix; nlinarith [mul_nonneg h0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx)]
theorem mix_mono {s x y x' y' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : x ≤ x') (hy : y ≤ y') : mix s x y ≤ mix s x' y' := by
  unfold mix; nlinarith [mul_nonneg h0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx)]
theorem exists_mix {a b x : ℝ} (h0 : a ≤ x) (h1 : x ≤ b) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = mix s a b := by
  rcases eq_or_lt_of_le (h0.trans h1) with h | h
  · exact ⟨0, le_rfl, zero_le_one, by unfold mix; linarith⟩
  · refine ⟨(x - a) / (b - a), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith), ?_⟩
    have : b - a ≠ 0 := by linarith
    unfold mix; field_simp; ring

/-- the tangent lies below the side -/
theorem lam_mix_le (t0 t1 tm : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    mix s (lam t0 tm (isq (V * V + tm * tm))) (lam t1 tm (isq (V * V + tm * tm))) ≤ ell (mix s t0 t1 / 16777216) := by
  have hq : √(16777216 * 16777216 + (tm:ℝ) * tm) ≤ isq (V * V + tm * tm) := by
    have := sqrt_le_isq (V * V + tm * tm); push_cast at this; exact this
  have hq0 : 0 < √(16777216 * 16777216 + (tm:ℝ) * tm) := by positivity
  have key : ∀ t : ℕ, (lam t tm (isq (V * V + tm * tm)) : ℝ) ≤ 12 * 4194304 * (16777216 * 16777216 + t * tm) / (16777216 * √(16777216 * 16777216 + (tm:ℝ) * tm)) := by
    intro t
    unfold lam
    refine Nat.cast_div_le.trans ?_
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  refine (mix_mono h0 h1 (key t0) (key t1)).trans ?_
  have e : ell (mix s t0 t1 / 16777216) = 12 * 4194304 * √(16777216 * 16777216 + mix s t0 t1 * mix s t0 t1) / 16777216 := by
    unfold ell; rw [sqrt_scale]; ring
  rw [e]
  have hcs : 16777216 * 16777216 + mix s t0 t1 * tm ≤ √(16777216 * 16777216 + mix s t0 t1 * mix s t0 t1) * √(16777216 * 16777216 + (tm:ℝ) * tm) := by
    rw [← sqrt_mul (by nlinarith [mul_self_nonneg (mix s t0 t1)])]
    apply le_sqrt_of_sq_le
    nlinarith [sq_nonneg (mix s t0 t1 - tm)]
  generalize √(16777216 * 16777216 + (tm:ℝ) * tm) = q at *
  generalize √(16777216 * 16777216 + mix s t0 t1 * mix s t0 t1) = r at *
  have : mix s (12 * 4194304 * (16777216 * 16777216 + (t0:ℝ) * tm) / (16777216 * q)) (12 * 4194304 * (16777216 * 16777216 + (t1:ℝ) * tm) / (16777216 * q))
      = 12 * 4194304 * (16777216 * 16777216 + mix s t0 t1 * tm) / (16777216 * q) := by unfold mix; field_simp; ring
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem ell_le_nu (t : ℕ) : ell ((t:ℝ) / 16777216) ≤ nu t := by
  have hq : √(16777216 * 16777216 + (t:ℝ) * t) ≤ isq (V * V + t * t) := by
    have := sqrt_le_isq (V * V + t * t); push_cast at this; exact this
  have e : ell ((t:ℝ) / 16777216) = 12 * 4194304 * √(16777216 * 16777216 + (t:ℝ) * t) / 16777216 := by unfold ell; rw [sqrt_scale]; ring
  rw [e]; unfold nu
  have h2 : 12 * U * isq (V * V + t * t) ≤ (12 * U * isq (V * V + t * t) / V + 1) * V := by
    have := Nat.lt_div_mul_add (a := 12 * U * isq (V * V + t * t)) (b := V) (by norm_num)
    rw [add_mul, one_mul]; exact this.le
  rw [div_le_iff₀ (by norm_num)]
  have h3 : (12 * 4194304 * (isq (V * V + t * t) : ℝ)) ≤ ((12 * U * isq (V * V + t * t) / V + 1 : ℕ) : ℝ) * 16777216 := by exact_mod_cast h2
  exact (mul_le_mul_of_nonneg_left hq (by norm_num)).trans h3

theorem ell_mix_le {x y s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ell (mix s x y) ≤ mix s (ell x) (ell y) := by
  unfold ell
  have hx := sqrt_nonneg (1 + x ^ 2); have hy := sqrt_nonneg (1 + y ^ 2)
  have hx2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  have hy2 : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := sq_sqrt (by positivity)
  have hc : 1 + x * y ≤ √(1 + x ^ 2) * √(1 + y ^ 2) := by
    rw [← sqrt_mul (by positivity)]; apply le_sqrt_of_sq_le; nlinarith [sq_nonneg (x - y)]
  have : √(1 + mix s x y ^ 2) ≤ mix s √(1 + x ^ 2) √(1 + y ^ 2) := by
    apply sqrt_le_iff.2
    constructor
    · unfold mix; nlinarith [mul_nonneg h0 hy, mul_nonneg (sub_nonneg.2 h1) hx]
    · have e : mix s √(1 + x ^ 2) √(1 + y ^ 2) ^ 2 = (1 - s) ^ 2 * √(1 + x ^ 2) ^ 2 + s ^ 2 * √(1 + y ^ 2) ^ 2
          + 2 * (s * (1 - s) * (√(1 + x ^ 2) * √(1 + y ^ 2))) := by unfold mix; ring
      rw [e, hx2, hy2]
      unfold mix; nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 hc)]
  unfold mix at *; nlinarith

theorem ust_spec {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ τ / (1 + √(1 + τ ^ 2)) ∧ τ / (1 + √(1 + τ ^ 2)) < 1 ∧
    τ * (1 - (τ / (1 + √(1 + τ ^ 2))) ^ 2) = 2 * (τ / (1 + √(1 + τ ^ 2))) := by
  have h0 : 0 ≤ √(1 + τ ^ 2) := sqrt_nonneg _
  have h1 : √(1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := sq_sqrt (by positivity)
  generalize √(1 + τ ^ 2) = r at *
  have hr : 0 < 1 + r := by positivity
  refine ⟨by positivity, (div_lt_one hr).2 (by nlinarith), ?_⟩
  field_simp
  nlinarith

theorem mix_ust_le {x y s : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h0 : 0 ≤ s) (h1 : s ≤ 1) : mix s (ust x) (ust y) ≤ ust (mix s x y) := by
  have hm : 0 ≤ mix s x y := le_mix h0 h1 hx (hx.trans hxy)
  obtain ⟨a0, a1, a2⟩ := ust_spec hx
  obtain ⟨b0, b1, b2⟩ := ust_spec (hx.trans hxy)
  obtain ⟨c0, c1, c2⟩ := ust_spec hm
  unfold ust
  have hE : mix s x y = (1 - s) * x + s * y := rfl
  generalize x / (1 + √(1 + x ^ 2)) = v at *
  generalize y / (1 + √(1 + y ^ 2)) = w at *
  generalize mix s x y / (1 + √(1 + mix s x y ^ 2)) = z at *
  have hvw : v ≤ w := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (by nlinarith : (0:ℝ) ≤ 1 - v ^ 2), mul_nonneg (hx.trans hxy) (by nlinarith : (0:ℝ) ≤ v ^ 2 - w ^ 2)]
  have hz : (1 - s) * v + s * w ≤ z := by
    by_contra hc; push Not at hc
    have hs' := sub_nonneg.2 h1
    have hb0 : 0 ≤ (1 - s) * v + s * w := by positivity
    have e1 : mix s x y * (1 - ((1 - s) * v + s * w) ^ 2) - 2 * ((1 - s) * v + s * w)
        = s * (1 - s) * ((w - v) * (y * (w + ((1 - s) * v + s * w)) - x * (v + ((1 - s) * v + s * w)))) := by
      rw [hE]
      have t1 : 2 * ((1 - s) * v + s * w) = (1 - s) * (x * (1 - v ^ 2)) + s * (y * (1 - w ^ 2)) := by rw [a2, b2]; ring
      rw [t1]; ring
    have e2 : 0 ≤ s * (1 - s) * ((w - v) * (y * (w + ((1 - s) * v + s * w)) - x * (v + ((1 - s) * v + s * w)))) := by
      apply mul_nonneg (mul_nonneg h0 hs')
      apply mul_nonneg (sub_nonneg.2 hvw)
      nlinarith [mul_nonneg (sub_nonneg.2 hxy) (add_nonneg b0 hb0), mul_nonneg hx (sub_nonneg.2 hvw)]
    nlinarith [mul_nonneg hm (by nlinarith : (0:ℝ) ≤ ((1 - s) * v + s * w) ^ 2 - z ^ 2)]
  unfold mix; nlinarith

theorem mu_le_ust (t : ℕ) : (mu t : ℝ) ≤ ust ((t:ℝ) / 16777216) := by
  have hq : √(16777216 * 16777216 + (t:ℝ) * t) ≤ isq (V * V + t * t) := by
    have := sqrt_le_isq (V * V + t * t); push_cast at this; exact this
  have h0 : 0 ≤ √(1 + ((t:ℝ) / 16777216) ^ 2) := sqrt_nonneg _
  have e : ust ((t:ℝ) / 16777216) = 12 * 4194304 * t / (16777216 + √(16777216 * 16777216 + (t:ℝ) * t)) := by
    unfold ust; rw [sqrt_scale]; field_simp
  rw [e]; unfold mu
  refine Nat.cast_div_le.trans ?_
  push_cast
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem mu_mix_le {t0 t1 : ℕ} (h : t0 ≤ t1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : mix s (mu t0) (mu t1) ≤ ust (mix s t0 t1 / 16777216) := by
  refine (mix_mono h0 h1 (mu_le_ust t0) (mu_le_ust t1)).trans ?_
  have h' : (t0:ℝ) / 16777216 ≤ (t1:ℝ) / 16777216 := by gcongr
  have := mix_ust_le (by positivity) h' h0 h1
  convert this using 2; unfold mix; ring

theorem ell_le_nu_mix (t0 t1 : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ell (mix s t0 t1 / 16777216) ≤ mix s (nu t0) (nu t1) := by
  have : mix s t0 t1 / 16777216 = mix s ((t0:ℝ) / 16777216) ((t1:ℝ) / 16777216) := by unfold mix; ring
  rw [this]
  exact (ell_mix_le h0 h1).trans (mix_mono h0 h1 (ell_le_nu _) (ell_le_nu _))
end SqCover
