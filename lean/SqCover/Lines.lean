import SqCover.Pwl
import Mathlib.Tactic.LinearCombination
/-! Soundness of the bounds for the lines. -/
namespace SqCover
open Real

theorem aff_abs_le {c d x x0 x1 M : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (e0 : |c + d * x0| ≤ M) (e1 : |c + d * x1| ≤ M) : |c + d * x| ≤ M := by
  rw [abs_le] at *
  constructor
  · exact (le_min e0.1 e1.1).trans (min_le_aff h0 h1)
  · have := min_le_aff (c := -c) (d := -d) h0 h1
    have h := (le_min (by linarith [e0.2] : -M ≤ -c + -d * x0) (by linarith [e1.2] : -M ≤ -c + -d * x1)).trans this
    linarith
theorem mix_abs_le {s x y M : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (e0 : |x| ≤ M) (e1 : |y| ≤ M) : |mix s x y| ≤ M := by
  rw [abs_le] at *
  exact ⟨le_mix h0 h1 e0.1 e1.1, mix_le h0 h1 e0.2 e1.2⟩

theorem cast_adist (a b : ℕ) : (adist a b : ℝ) = |(a:ℝ) - b| := by
  unfold adist
  rcases le_total a b with h | h
  · have : (a:ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, abs_of_nonpos (by linarith)]; push_cast [Nat.cast_sub h]; ring
  · have : (b:ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, abs_of_nonneg (by linarith)]; push_cast [Nat.cast_sub h]; ring

theorem dist4_spec (p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃ : ℕ) : |(p₀:ℝ) - r₀| ≤ 16777216 * dist4 p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃ ∧ |(p₁:ℝ) - r₁| ≤ 16777216 * dist4 p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃
    ∧ |(p₂:ℝ) - r₂| ≤ 16777216 * dist4 p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃ ∧ |(p₃:ℝ) - r₃| ≤ 16777216 * dist4 p₀ r₀ p₁ r₁ p₂ r₂ p₃ r₃ := by
  simp only [← cast_adist]
  unfold dist4
  generalize adist p₀ r₀ = a; generalize adist p₁ r₁ = b; generalize adist p₂ r₂ = c; generalize adist p₃ r₃ = d
  have h : max (max a b) (max c d) < max (max a b) (max c d) / 16777216 * 16777216 + 16777216 := Nat.lt_div_mul_add (by norm_num)
  have e : ∀ x : ℕ, x ≤ max (max a b) (max c d) → (x:ℝ) ≤ 16777216 * ((max (max a b) (max c d) / V + 1 : ℕ) : ℝ) := by
    intro x hx
    have : x ≤ 16777216 * (max (max a b) (max c d) / V + 1) := by
      change x ≤ 16777216 * (max (max a b) (max c d) / 16777216 + 1)
      omega
    exact_mod_cast this
  exact ⟨e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)⟩

/-- the box at a given relative position in the slope interval -/
structure Box.At (B : Box) (p : Pos) (s : ℝ) : Prop extends B.Has p where
  s0 : 0 ≤ s
  s1 : s ≤ 1
  hs : p.t = mix s B.t0 B.t1

theorem dX_sound {C : Chart} {B : Box} {p : Pos} {s : ℝ} (h : B.At p s) (l0 l1 x y : ℕ) :
    |C.α p + mix s l0 l1 - p.s * y - x| ≤ dX C B l0 l1 x y := by
  obtain ⟨a, b, t⟩ := p
  have hs := h.hs; simp only at hs; subst hs
  obtain ⟨h1, h2, h3, h4⟩ := dist4_spec (Pp C B.a0 B.t0 + V * l0) (V * x + B.t0 * y) (Pp C B.a1 B.t0 + V * l0) (V * x + B.t0 * y)
    (Pp C B.a0 B.t1 + V * l1) (V * x + B.t1 * y) (Pp C B.a1 B.t1 + V * l1) (V * x + B.t1 * y)
  change _ ≤ 16777216 * ((dX C B l0 l1 x y : ℕ) : ℝ) at h1 h2 h3 h4
  generalize ((dX C B l0 l1 x y : ℕ) : ℝ) = D at *
  push_cast at h1 h2 h3 h4
  rw [cast_Pp C _ _ b, α_aff] at h1 h2 h3 h4
  have k0 := aff_abs_le (c := (if C.tx then 16777216 * C.X else (B.t0:ℝ) * C.y₀) + 16777216 * l0 - (16777216 * x + B.t0 * y))
    (d := if C.tx then (B.t0:ℝ) else 16777216) h.a0 h.a1 (by convert h1 using 2; ring) (by convert h2 using 2; ring)
  have k1 := aff_abs_le (c := (if C.tx then 16777216 * C.X else (B.t1:ℝ) * C.y₀) + 16777216 * l1 - (16777216 * x + B.t1 * y))
    (d := if C.tx then (B.t1:ℝ) else 16777216) h.a0 h.a1 (by convert h3 using 2; ring) (by convert h4 using 2; ring)
  have := mix_abs_le h.s0 h.s1 k0 k1
  have e : mix s ((if C.tx then 16777216 * C.X else (B.t0:ℝ) * C.y₀) + 16777216 * l0 - (16777216 * x + B.t0 * y) + (if C.tx then (B.t0:ℝ) else 16777216) * a)
      ((if C.tx then 16777216 * C.X else (B.t1:ℝ) * C.y₀) + 16777216 * l1 - (16777216 * x + B.t1 * y) + (if C.tx then (B.t1:ℝ) else 16777216) * a)
      = 16777216 * (C.α ⟨a, b, mix s B.t0 B.t1⟩ + mix s l0 l1 - (⟨a, b, mix s B.t0 B.t1⟩ : Pos).s * y - x) := by
    rw [α_mix]
    have e0 := α_aff C a b B.t0
    have e1 := α_aff C a b B.t1
    unfold mix Pos.s
    linear_combination (-(1 - s)) * e0 - s * e1
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16777216)] at this
  linarith

theorem dY_sound {C : Chart} {B : Box} {p : Pos} {s : ℝ} (h : B.At p s) (l0 l1 x y : ℕ) :
    |C.β p + p.s * x + mix s l0 l1 - y| ≤ dY C B l0 l1 x y := by
  obtain ⟨a, b, t⟩ := p
  have hs := h.hs; simp only at hs; subst hs
  obtain ⟨h1, h2, h3, h4⟩ := dist4_spec (Qp C B.b0 + B.t0 * x + V * l0) (V * y + Qm C B.b0 B.t0) (Qp C B.b1 + B.t0 * x + V * l0) (V * y + Qm C B.b1 B.t0)
    (Qp C B.b0 + B.t1 * x + V * l1) (V * y + Qm C B.b0 B.t1) (Qp C B.b1 + B.t1 * x + V * l1) (V * y + Qm C B.b1 B.t1)
  change _ ≤ 16777216 * ((dY C B l0 l1 x y : ℕ) : ℝ) at h1 h2 h3 h4
  generalize ((dY C B l0 l1 x y : ℕ) : ℝ) = D at *
  have q : ∀ q t l : ℕ, ((Qp C q + t * x + V * l : ℕ) : ℝ) - ((V * y + Qm C q t : ℕ) : ℝ)
      = (if C.ty then 16777216 * C.Y else - ((t:ℝ) * C.x₀)) + t * x + 16777216 * l - 16777216 * y + (if C.ty then - (t:ℝ) else 16777216) * q := by
    intro q t l
    have := cast_Q C q t a
    rw [β_aff] at this
    push_cast; linarith
  rw [q] at h1 h2 h3 h4
  have k0 := aff_abs_le h.b0 h.b1 h1 h2
  have k1 := aff_abs_le h.b0 h.b1 h3 h4
  have := mix_abs_le h.s0 h.s1 k0 k1
  have e : mix s ((if C.ty then 16777216 * C.Y else - ((B.t0:ℝ) * C.x₀)) + B.t0 * x + 16777216 * l0 - 16777216 * y + (if C.ty then - (B.t0:ℝ) else 16777216) * b)
      ((if C.ty then 16777216 * C.Y else - ((B.t1:ℝ) * C.x₀)) + B.t1 * x + 16777216 * l1 - 16777216 * y + (if C.ty then - (B.t1:ℝ) else 16777216) * b)
      = 16777216 * (C.β ⟨a, b, mix s B.t0 B.t1⟩ + (⟨a, b, mix s B.t0 B.t1⟩ : Pos).s * x + mix s l0 l1 - y) := by
    rw [β_mix]
    have e0 := β_aff C a b B.t0
    have e1 := β_aff C a b B.t1
    unfold mix Pos.s
    linear_combination (-(1 - s)) * e0 - s * e1
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16777216)] at this
  linarith

/-- where an end lies on the line `x = 12 I` -/
noncomputable def vpos (C : Chart) (p : Pos) (l m : ℝ) (I : ℕ) : End → ℝ
  | .edge hi => C.β p + p.s * (ci I * U : ℕ) + if hi then l else 0
  | .cross => p.a
  | .crossU => p.a + m
/-- where an end lies on the line `y = 12 I` -/
noncomputable def hpos (C : Chart) (p : Pos) (l m : ℝ) (I : ℕ) : End → ℝ
  | .edge hi => C.α p - p.s * (ci I * U : ℕ) + if hi then l else 0
  | .cross => p.b
  | .crossU => p.b - m

theorem vEnd_sound {C : Chart} {B : Box} {p : Pos} {s : ℝ} (h : B.At p s) (G : Geo) (I : ℕ) (e : End) :
    |vpos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) I e - (vEnd C B G I e).1| ≤ (vEnd C B G I e).2 := by
  cases e with
  | edge hi =>
    simp only [vEnd, vpos]
    cases hi
    · have := dY_sound (C := C) h 0 0 (ci I * U) ((Qp C ((B.b0 + B.b1) / 2) + G.tm * (ci I * U) + V * ((0 + 0) / 2) - Qm C ((B.b0 + B.b1) / 2) G.tm) / V)
      have e : mix s ((0:ℕ):ℝ) ((0:ℕ):ℝ) = 0 := by unfold mix; push_cast; ring
      rw [e] at this
      simpa using this
    · have := dY_sound (C := C) h G.l0 G.l1 (ci I * U) ((Qp C ((B.b0 + B.b1) / 2) + G.tm * (ci I * U) + V * ((G.l0 + G.l1) / 2) - Qm C ((B.b0 + B.b1) / 2) G.tm) / V)
      simpa using this
  | cross =>
    simp only [vEnd, vpos]
    generalize (B.a0 + B.a1) / 2 = z
    have := aff_abs_le (c := -(z:ℝ)) (d := 1) (M := max (adist B.a0 z : ℝ) (adist B.a1 z)) h.a0 h.a1
      (by rw [cast_adist]; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    push_cast; convert this using 2; ring
  | crossU =>
    simp only [vEnd, vpos]
    generalize (B.a0 + B.a1) / 2 + (G.m0 + G.m1) / 2 = z
    have k0 := aff_abs_le (c := (G.m0:ℝ) - z) (d := 1) (M := max (adist (B.a0 + G.m0) z : ℝ) (adist (B.a1 + G.m0) z)) h.a0 h.a1
      (by rw [cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    have k1 := aff_abs_le (c := (G.m1:ℝ) - z) (d := 1) (M := max (adist (B.a0 + G.m1) z : ℝ) (adist (B.a1 + G.m1) z)) h.a0 h.a1
      (by rw [cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    have := mix_abs_le h.s0 h.s1 (k0.trans (le_max_left _ _)) (k1.trans (le_max_right _ _))
    push_cast at *; convert this using 2; unfold mix; ring

theorem hEnd_sound {C : Chart} {B : Box} {p : Pos} {s : ℝ} (h : B.At p s) (G : Geo) (I : ℕ) (e : End) :
    |hpos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) I e - (hEnd C B G I e).1| ≤ (hEnd C B G I e).2 := by
  cases e with
  | edge hi =>
    simp only [hEnd, hpos]
    cases hi
    · have := dX_sound (C := C) h 0 0 ((Pp C ((B.a0 + B.a1) / 2) G.tm + V * ((0 + 0) / 2) - G.tm * (ci I * U)) / V) (ci I * U)
      have e : mix s ((0:ℕ):ℝ) ((0:ℕ):ℝ) = 0 := by unfold mix; push_cast; ring
      rw [e] at this
      simpa using this
    · have := dX_sound (C := C) h G.l0 G.l1 ((Pp C ((B.a0 + B.a1) / 2) G.tm + V * ((G.l0 + G.l1) / 2) - G.tm * (ci I * U)) / V) (ci I * U)
      simp only [ite_true] at *
      convert this using 2; ring
  | cross =>
    simp only [hEnd, hpos]
    generalize (B.b0 + B.b1) / 2 = z
    have := aff_abs_le (c := -(z:ℝ)) (d := 1) (M := max (adist B.b0 z : ℝ) (adist B.b1 z)) h.b0 h.b1
      (by rw [cast_adist]; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    push_cast; convert this using 2; ring
  | crossU =>
    simp only [hEnd, hpos]
    generalize (B.b0 + B.b1) / 2 - (G.m0 + G.m1) / 2 = z
    have k0 := aff_abs_le (c := -(z:ℝ) - G.m0) (d := 1) (M := max (adist B.b0 (z + G.m0) : ℝ) (adist B.b1 (z + G.m0))) h.b0 h.b1
      (by rw [cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    have k1 := aff_abs_le (c := -(z:ℝ) - G.m1) (d := 1) (M := max (adist B.b0 (z + G.m1) : ℝ) (adist B.b1 (z + G.m1))) h.b0 h.b1
      (by rw [cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_left _ _))
      (by rw [cast_adist, cast_adist]; push_cast; exact le_trans (le_of_eq (by congr 1; ring)) (le_max_right _ _))
    have := mix_abs_le h.s0 h.s1 (k0.trans (le_max_left _ _)) (k1.trans (le_max_right _ _))
    push_cast at *; convert this using 2; unfold mix; ring
end SqCover
