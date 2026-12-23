import SqCover.Chart
/-! The value of a bound at a square, and its sign on a box. -/
namespace SqCover
open Real

/-- value of the bound at a square; `l`, `m` stand for the interpolated bounds of `ℓ` and `u` -/
noncomputable def Coef.val (C : Chart) (c : Coef) (p : Pos) (l m : ℝ) : ℝ :=
  c.c0 + c.cA * (16777216 * C.α p) + c.cB * (16777216 * C.β p) + c.cq * p.a + c.cr * p.b + c.ct * p.t + c.cl * (16777216 * l) + c.cu * (16777216 * m) - c.err

theorem min_le_aff {c d x x0 x1 : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) : min (c + d * x0) (c + d * x1) ≤ c + d * x := by
  rcases le_total 0 d with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

theorem cast_Pp (C : Chart) (q t : ℕ) (b : ℝ) : (Pp C q t : ℝ) = 16777216 * C.α ⟨q, b, t⟩ := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases tx <;> simp only [Pp, Chart.α, Chart.X, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring
theorem cast_Q (C : Chart) (q t : ℕ) (a : ℝ) : (Qp C q : ℝ) - Qm C q t = 16777216 * C.β ⟨a, q, t⟩ := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases ty <;> simp only [Qp, Qm, Chart.β, Chart.Y, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring

/-- `α` is affine in `a` for fixed slope, and the other way round -/
theorem α_aff (C : Chart) (a b t : ℝ) : 16777216 * C.α ⟨a, b, t⟩ = (if C.tx then 16777216 * C.X else t * C.y₀) + (if C.tx then t else 16777216) * a := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases tx <;> simp only [Chart.α, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> ring
theorem β_aff (C : Chart) (a b t : ℝ) : 16777216 * C.β ⟨a, b, t⟩ = (if C.ty then 16777216 * C.Y else - (t * C.x₀)) + (if C.ty then - t else 16777216) * b := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases ty <;> simp only [Chart.β, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> ring
theorem α_mix (C : Chart) (a b t0 t1 s : ℝ) : C.α ⟨a, b, mix s t0 t1⟩ = mix s (C.α ⟨a, b, t0⟩) (C.α ⟨a, b, t1⟩) := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases tx <;> simp only [Chart.α, Pos.s, Bool.false_eq_true, ite_true, ite_false, mix] <;> ring
theorem β_mix (C : Chart) (a b t0 t1 s : ℝ) : C.β ⟨a, b, mix s t0 t1⟩ = mix s (C.β ⟨a, b, t0⟩) (C.β ⟨a, b, t1⟩) := by
  obtain ⟨tx, J, ty, J'⟩ := C
  cases ty <;> simp only [Chart.β, Pos.s, Bool.false_eq_true, ite_true, ite_false, mix] <;> ring

theorem val_mix (C : Chart) (c : Coef) (a b t0 t1 l0 l1 m0 m1 s : ℝ) :
    c.val C ⟨a, b, mix s t0 t1⟩ (mix s l0 l1) (mix s m0 m1) = mix s (c.val C ⟨a, b, t0⟩ l0 m0) (c.val C ⟨a, b, t1⟩ l1 m1) := by
  unfold Coef.val; rw [α_mix, β_mix]; unfold mix; ring

/-- the sign test at one end of the slope interval -/
theorem val_nonneg_end {C : Chart} {c : Coef} {a0 a1 b0 b1 t l m : ℕ} {a b : ℝ} (ha0 : (a0:ℝ) ≤ a) (ha1 : a ≤ a1) (hb0 : (b0:ℝ) ≤ b) (hb1 : b ≤ b1)
    (h : (c.err : ℤ) ≤ f0 c t l m + min (f1 C c a0 t) (f1 C c a1 t) + min (f2 C c b0 t) (f2 C c b1 t)) : 0 ≤ c.val C ⟨a, b, t⟩ l m := by
  have h' : ((c.err : ℤ) : ℝ) ≤ ((f0 c t l m + min (f1 C c a0 t) (f1 C c a1 t) + min (f2 C c b0 t) (f2 C c b1 t) : ℤ) : ℝ) := by exact_mod_cast h
  push_cast [f0, f1, f2] at h'
  rw [cast_Pp C a0 t b, cast_Pp C a1 t b, cast_Q C b0 t a, cast_Q C b1 t a, α_aff, α_aff, β_aff, β_aff] at h'
  unfold Coef.val
  rw [α_aff, β_aff]
  simp only at *
  generalize (if C.tx then 16777216 * C.X else (t:ℝ) * C.y₀) = u at *
  generalize (if C.tx then (t:ℝ) else 16777216) = v at *
  generalize (if C.ty then 16777216 * C.Y else - ((t:ℝ) * C.x₀)) = w at *
  generalize (if C.ty then - (t:ℝ) else 16777216) = z at *
  have e1 := min_le_aff (c := c.cA * u) (d := c.cA * v + c.cq) ha0 ha1
  have e2 := min_le_aff (c := c.cB * w) (d := c.cB * z + c.cr) hb0 hb1
  rw [show (c.cA : ℝ) * u + (c.cA * v + c.cq) * a0 = c.cA * (u + v * a0) + c.cq * a0 by ring,
    show (c.cA : ℝ) * u + (c.cA * v + c.cq) * a1 = c.cA * (u + v * a1) + c.cq * a1 by ring] at e1
  rw [show (c.cB : ℝ) * w + (c.cB * z + c.cr) * b0 = c.cB * (w + z * b0) + c.cr * b0 by ring,
    show (c.cB : ℝ) * w + (c.cB * z + c.cr) * b1 = c.cB * (w + z * b1) + c.cr * b1 by ring] at e2
  linarith

theorem final_sound {C : Chart} {B : Box} {G : Geo} {c : Coef} {p : Pos} {s : ℝ} (h : final C B G c = true) (hB : B.Has p)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hs : p.t = mix s B.t0 B.t1) : 0 ≤ c.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) := by
  simp only [final, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, b, t⟩ := p
  simp only at hs; subst hs
  rw [val_mix]
  exact le_mix s0 s1 (val_nonneg_end hB.a0 hB.a1 hB.b0 hB.b1 h.1) (val_nonneg_end hB.a0 hB.a1 hB.b0 hB.b1 h.2)
end SqCover
