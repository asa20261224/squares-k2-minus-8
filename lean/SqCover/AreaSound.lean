import SqCover.Corner
import SqCover.Chords
/-! Soundness of `areaCoef`. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

theorem hd_of {c m D : ℝ} {us vs W : ℕ} {σ : ℝ} (h0 : |c + m * vs - us| ≤ D) (h1 : |c + m * (vs + W) - (us + σ)| ≤ D) :
    ∀ w : ℝ, 0 ≤ w → w ≤ W → |(c + m * (vs + w)) * W - (us * W + σ * w)| ≤ D * W := by
  intro w w0 w1
  have hW : (0:ℝ) ≤ W := Nat.cast_nonneg _
  have := aff_abs_le (c := (c + m * vs - us) * W) (d := m * W - σ) (M := D * W) w0 w1
    (by rw [mul_zero, add_zero, abs_mul, abs_of_nonneg hW]; exact mul_le_mul_of_nonneg_right h0 hW)
    (by rw [show (c + m * vs - us) * W + (m * W - σ) * W = (c + m * (vs + W) - (us + σ)) * W by ring, abs_mul, abs_of_nonneg hW]
        exact mul_le_mul_of_nonneg_right h1 hW)
  convert this using 2; ring

theorem measurable_sq (α β s ℓ : ℝ) : MeasurableSet (sq α β s ℓ) := by
  unfold sq
  simp only [ofPred_and]
  refine (measurableSet_le measurable_const (by fun_prop)).inter ((measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter (measurableSet_le (by fun_prop) measurable_const)))

theorem mem_crn_pos {p : Prop} [Decidable p] (hp : p) {sx sy : Bool} {x y a b ξ η : ℝ} (hx : if sx then x - a < ξ ∧ ξ ≤ x else x < ξ ∧ ξ ≤ x + a)
    (hy : if sy then y - b < η ∧ η ≤ y else y < η ∧ η ≤ y + b) : (ξ, η) ∈ crn p sx sy x y a b := by
  unfold crn; rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  cases sx <;> cases sy <;> exact ⟨hx, hy⟩
theorem mem_crn_neg {p : Prop} [Decidable p] (hp : ¬p) {sx sy : Bool} {x y a b ξ η : ℝ} (hx : if sx then x < ξ ∧ ξ ≤ x + a else x - a < ξ ∧ ξ ≤ x)
    (hy : if sy then y < η ∧ η ≤ y + b else y - b < η ∧ η ≤ y) : (ξ, η) ∈ crn p sx sy x y a b := by
  unfold crn; rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  cases sx <;> cases sy <;> exact ⟨hx, hy⟩

section corners
variable {α β τ x y a b : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
include t0 t1
open Classical

/-- left edge `x + τ y = α` and top edge `y - τ x = β` near `(x,y)` -/
theorem corner1 (h1 : |α + -τ * y - x| ≤ a) (h2 : |β + τ * x - y| ≤ b) :
    (∀ ξ η, α + -τ * η < ξ → ξ ≤ x → β + τ * ξ < η → η ≤ y → (ξ, η) ∈ crn (α + -τ * y < x) true true x y a (b + a)) ∧
    (∀ ξ η, x < ξ → ξ < α + -τ * η → y < η → η ≤ β + τ * ξ → (ξ, η) ∈ crn (α + -τ * y < x) true true x y a (b + a)) := by
  rw [abs_le] at h1 h2
  constructor
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q4)
    have := mul_nonneg t0 (sub_nonneg.2 q2)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q2)
    exact mem_crn_pos (by linarith) ⟨by linarith, q2⟩ ⟨by linarith, q4⟩
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q3.le)
    have := mul_nonneg t0 (sub_nonneg.2 q1.le)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q1.le)
    exact mem_crn_neg (by linarith) ⟨q1, by linarith⟩ ⟨q3, by linarith⟩

/-- left edge and bottom edge -/
theorem corner2 (h1 : |α + -τ * y - x| ≤ a) (h2 : |β + τ * x - y| ≤ b) :
    (∀ ξ η, α + -τ * η < ξ → ξ ≤ x → y < η → η < β + τ * ξ → (ξ, η) ∈ crn (y < β + τ * x) true false x y (a + b) b) ∧
    (∀ ξ η, x < ξ → ξ < α + -τ * η → β + τ * ξ < η → η ≤ y → (ξ, η) ∈ crn (y < β + τ * x) true false x y (a + b) b) := by
  rw [abs_le] at h1 h2
  constructor
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q3.le)
    have := mul_nonneg t0 (sub_nonneg.2 q2)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q3.le)
    exact mem_crn_pos (by linarith) ⟨by linarith, q2⟩ ⟨q3, by linarith⟩
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q4)
    have := mul_nonneg t0 (sub_nonneg.2 q1.le)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q4)
    exact mem_crn_neg (by linarith) ⟨q1, by linarith⟩ ⟨by linarith, q4⟩

/-- right edge and bottom edge -/
theorem corner3 (h1 : |α + -τ * y - x| ≤ a) (h2 : |β + τ * x - y| ≤ b) :
    (∀ ξ η, α + -τ * η < ξ → ξ ≤ x → β + τ * ξ < η → η ≤ y → (ξ, η) ∈ crn (α + -τ * y < x) true true x y a (b + a)) ∧
    (∀ ξ η, x < ξ → ξ ≤ α + -τ * η → y < η → η < β + τ * ξ → (ξ, η) ∈ crn (α + -τ * y < x) true true x y a (b + a)) := by
  refine ⟨(corner1 t0 t1 h1 h2).1, ?_⟩
  rw [abs_le] at h1 h2
  intro ξ η q1 q2 q3 q4
  have := mul_nonneg t0 (sub_nonneg.2 q3.le)
  have := mul_nonneg t0 (sub_nonneg.2 q1.le)
  have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q1.le)
  exact mem_crn_neg (by linarith) ⟨q1, by linarith⟩ ⟨q3, by linarith⟩

/-- right edge and top edge -/
theorem corner4 (h1 : |α + -τ * y - x| ≤ a) (h2 : |β + τ * x - y| ≤ b) :
    (∀ ξ η, x < ξ → ξ ≤ α + -τ * η → β + τ * ξ < η → η ≤ y → (ξ, η) ∈ crn (β + τ * x < y) false true x y (a + b) b) ∧
    (∀ ξ η, α + -τ * η < ξ → ξ ≤ x → y < η → η ≤ β + τ * ξ → (ξ, η) ∈ crn (β + τ * x < y) false true x y (a + b) b) := by
  rw [abs_le] at h1 h2
  constructor
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q4)
    have := mul_nonneg t0 (sub_nonneg.2 q1.le)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q4)
    exact mem_crn_pos (by linarith) ⟨q1, by linarith⟩ ⟨by linarith, q4⟩
  · intro ξ η q1 q2 q3 q4
    have := mul_nonneg t0 (sub_nonneg.2 q3.le)
    have := mul_nonneg t0 (sub_nonneg.2 q2)
    have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 q3.le)
    exact mem_crn_neg (by linarith) ⟨by linarith, q2⟩ ⟨q3, by linarith⟩
end corners

open Classical in
/-- the geometry behind `areaCoef`: everything in real numbers -/
theorem area_real (h : TabOK T) {x1 x2 x3 x4 y1 y2 y3 y4 dL1 dL2 dR3 dR4 dB2 dB3 dT1 dT4 : ℕ} {α β τ l : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1)
    (o1 : x1 ≤ x2) (o2 : x2 ≤ x4) (o3 : x4 ≤ x3) (o4 : y2 ≤ y3) (o5 : y3 ≤ y1) (o6 : y1 ≤ y4) (g3 : x3 < T.s * 4194304) (g4 : y4 < T.s * 4194304)
    (u2 : dL2 + dB2 ≤ 4194304) (u1 : dL1 + dT1 ≤ 4194304) (u3 : dR3 + dB3 ≤ 4194304) (u4 : dR4 + dT4 ≤ 4194304)
    (c1 : x2 + dR3 ≤ x3) (c2 : x1 + dL1 ≤ x4) (c3 : y3 + dT4 ≤ y4) (c4 : y2 + dB2 ≤ y1)
    (hL1 : |α + -τ * y1 - x1| ≤ dL1) (hL2 : |α + -τ * y2 - x2| ≤ dL2) (hR3 : |α + l + -τ * y3 - x3| ≤ dR3) (hR4 : |α + l + -τ * y4 - x4| ≤ dR4)
    (hB2 : |β + τ * x2 - y2| ≤ dB2) (hB3 : |β + τ * x3 - y3| ≤ dB3) (hT1 : |β + l + τ * x1 - y1| ≤ dT1) (hT4 : |β + l + τ * x4 - y4| ≤ dT4) :
    MM T.s T.dens x1 y1 + MM T.s T.dens x3 y3 - MM T.s T.dens x2 y2 - MM T.s T.dens x4 y4
      - (∫ y in (y2:ℝ)..y1, GG T.s T.dens (α + -τ * y) y) + (∫ y in (y3:ℝ)..y4, GG T.s T.dens (α + l + -τ * y) y)
      - (∫ x in (x2:ℝ)..x3, GG T.s T.dens (β + τ * x) x) + (∫ x in (x1:ℝ)..x4, GG T.s T.dens (β + l + τ * x) x)
      ≤ (∫ q in sq α β τ l, gd T.s T.dens q.1 q.2) + (at' T.c3 T.s (x1 / U) (y1 / U) * (dL1 * (dT1 + dL1)) : ℕ)
        + (at' T.c3 T.s (x2 / U) (y2 / U) * ((dL2 + dB2) * dB2) : ℕ) + (at' T.c3 T.s (x3 / U) (y3 / U) * (dR3 * (dB3 + dR3)) : ℕ)
        + (at' T.c3 T.s (x4 / U) (y4 / U) * ((dR4 + dT4) * dT4) : ℕ) := by
  have o1' : (x1:ℝ) ≤ x2 := by exact_mod_cast o1
  have o2' : (x2:ℝ) ≤ x4 := by exact_mod_cast o2
  have o3' : (x4:ℝ) ≤ x3 := by exact_mod_cast o3
  have o4' : (y2:ℝ) ≤ y3 := by exact_mod_cast o4
  have o5' : (y3:ℝ) ≤ y1 := by exact_mod_cast o5
  have o6' : (y1:ℝ) ≤ y4 := by exact_mod_cast o6
  have c1' : (x2:ℝ) + dR3 ≤ x3 := by exact_mod_cast c1
  have c2' : (x1:ℝ) + dL1 ≤ x4 := by exact_mod_cast c2
  have c3' : (y3:ℝ) + dT4 ≤ y4 := by exact_mod_cast c3
  have c4' : (y2:ℝ) + dB2 ≤ y1 := by exact_mod_cast c4
  have k1 := corner1 t0 t1 hL1 hT1
  have k2 := corner2 t0 t1 hL2 hB2
  have k3 := corner3 t0 t1 hR3 hB3
  have k4 := corner4 t0 t1 hR4 hT4
  have i1 := crn_int h (x := x1) (y := y1) (a := dL1) (b := dT1 + dL1) (by omega) (by omega) (by omega) (by omega) (α + -τ * y1 < x1) true true
  have i2 := crn_int h (x := x2) (y := y2) (a := dL2 + dB2) (b := dB2) (by omega) (by omega) (by omega) (by omega) ((y2:ℝ) < β + τ * x2) true false
  have i3 := crn_int h (x := x3) (y := y3) (a := dR3) (b := dB3 + dR3) (by omega) (by omega) (by omega) (by omega) (α + l + -τ * y3 < x3) true true
  have i4 := crn_int h (x := x4) (y := y4) (a := dR4 + dT4) (b := dT4) (by omega) (by omega) (by omega) (by omega) (β + l + τ * x4 < y4) false true
  rw [Nat.cast_add] at i1 i2 i3 i4
  rw [abs_le] at hL1 hR3 hB2 hT4
  have hLa : Antitone (fun y : ℝ => α + -τ * y) := fun a b hab => by have := mul_nonneg t0 (sub_nonneg.2 hab); simp only; linarith
  have hRa : Antitone (fun y : ℝ => α + l + -τ * y) := fun a b hab => by have := mul_nonneg t0 (sub_nonneg.2 hab); simp only; linarith
  have hBa : Monotone (fun x : ℝ => β + τ * x) := fun a b hab => by have := mul_nonneg t0 (sub_nonneg.2 hab); simp only; linarith
  have hTa : Monotone (fun x : ℝ => β + l + τ * x) := fun a b hab => by have := mul_nonneg t0 (sub_nonneg.2 hab); simp only; linarith
  have hQ : ∀ ξ η : ℝ, α + -τ * η ≤ ξ → ξ ≤ α + l + -τ * η → β + τ * ξ ≤ η → η ≤ β + l + τ * ξ → (ξ, η) ∈ sq α β τ l :=
    fun ξ η a b c d => ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  have key := area_lower (n := T.s) (g := T.dens) T.dens_nonneg (fun i hi k hk => by unfold Tab.dens; rw [h.sym i hi k hk])
    (Nat.cast_nonneg x1) (Nat.cast_nonneg y2) o1' o2' o3' o4' o5' o6' hLa hRa hBa hTa (measurable_sq α β τ l) (measurable_crn _ _ _ _ _ _ _) (measurable_crn _ _ _ _ _ _ _)
    (measurable_crn _ _ _ _ _ _ _) (measurable_crn _ _ _ _ _ _ _) hQ (by linarith [hR3.1]) (by linarith [hL1.2]) (by linarith [hT4.1]) (by linarith [hB2.2])
    k1.1 k1.2 k2.1 k2.2 k3.1 k3.2 k4.1 k4.2
  linarith

set_option maxHeartbeats 1000000 in
theorem areaCoef_sound (h : TabOK T) {C : Chart} {B : Box} {G : Geo} {c : Coef} {p : Pos} {s m : ℝ} (e : areaCoef T C B G = some c) (hB : B.At p s)
    (t0 : 0 ≤ p.s) (t1 : p.s ≤ 1) :
    c.val C p (mix s G.l0 G.l1) m + 144 * T.sc * 4194304 * (2 * 4194304 * 16777216)
      ≤ 2 * 16777216 * ∫ q in sq (C.α p) (C.β p) p.s (mix s G.l0 G.l1), gd T.s T.dens q.1 q.2 := by
  have z0 : mix s ((0:ℕ):ℝ) ((0:ℕ):ℝ) = 0 := by unfold mix; push_cast; ring
  have hL1 := dX_sound (C := C) hB 0 0 G.x1 G.y1
  have hL2 := dX_sound (C := C) hB 0 0 G.x2 G.y2
  have hR3 := dX_sound (C := C) hB G.l0 G.l1 G.x3 G.y3
  have hR4 := dX_sound (C := C) hB G.l0 G.l1 G.x4 G.y4
  have hB2 := dY_sound (C := C) hB 0 0 G.x2 G.y2
  have hB3 := dY_sound (C := C) hB 0 0 G.x3 G.y3
  have hT1 := dY_sound (C := C) hB G.l0 G.l1 G.x1 G.y1
  have hT4 := dY_sound (C := C) hB G.l0 G.l1 G.x4 G.y4
  rw [z0] at hL1 hL2 hB2 hB3
  unfold areaCoef at e
  simp only at e
  generalize dX C B 0 0 G.x1 G.y1 = dL1 at *
  generalize dX C B 0 0 G.x2 G.y2 = dL2 at *
  generalize dX C B G.l0 G.l1 G.x3 G.y3 = dR3 at *
  generalize dX C B G.l0 G.l1 G.x4 G.y4 = dR4 at *
  generalize dY C B 0 0 G.x2 G.y2 = dB2 at *
  generalize dY C B 0 0 G.x3 G.y3 = dB3 at *
  generalize dY C B G.l0 G.l1 G.x1 G.y1 = dT1 at *
  generalize dY C B G.l0 G.l1 G.x4 G.y4 = dT4 at *
  split_ifs at e with g1 g2
  push Not at g1 g2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := g2
  have hts : p.t = 16777216 * p.s := by unfold Pos.s; ring
  generalize hl : mix s (G.l0:ℝ) (G.l1:ℝ) = l at *
  obtain ⟨l0, l1, m0, m1, tm, x2, y2, ee, te⟩ := G
  simp only [Geo.x1, Geo.x3, Geo.x4, Geo.y1, Geo.y3, Geo.y4] at *
  replace a1 : te + 2 * 4194304 ≤ x2 := a1
  replace a2 : 2 * 4194304 ≤ y2 := a2
  replace a3 : x2 + ee + 4 * 4194304 < T.s * 4194304 := a3
  replace a4 : y2 + ee + te + 4 * 4194304 < T.s * 4194304 := a4
  replace b1 : dL2 + dB2 ≤ 4194304 := b1
  replace b2 : dL1 + dT1 ≤ 4194304 := b2
  replace b3 : dR3 + dB3 ≤ 4194304 := b3
  replace b4 : dR4 + dT4 ≤ 4194304 := b4
  replace b5 : max dL1 dL2 + 1 ≤ 4194304 := b5
  replace b6 : max dR3 dR4 + 1 ≤ 4194304 := b6
  replace b7 : max dB2 dB3 + 1 ≤ 4194304 := b7
  replace b8 : max dT1 dT4 + 1 ≤ 4194304 := b8
  split at e
  · next L R Bo To eL eR eB eT =>
    simp only [Option.some.injEq] at e
    have e1 : ((x2 - te : ℕ) : ℝ) = x2 - te := Nat.cast_sub (by omega)
    have e2 : ((x2 + ee - te : ℕ) : ℝ) = x2 + ee - te := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have rR := area_real h (x1 := x2 - te) (x2 := x2) (x3 := x2 + ee) (x4 := x2 + ee - te) (y1 := y2 + ee) (y2 := y2) (y3 := y2 + te) (y4 := y2 + ee + te)
      (dL1 := dL1) (dL2 := dL2) (dR3 := dR3) (dR4 := dR4) (dB2 := dB2) (dB3 := dB3) (dT1 := dT1) (dT4 := dT4) (α := C.α p) (β := C.β p) (τ := p.s) (l := l) t0 t1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b1 b2 b3 b4 (by omega) (by omega) (by omega) (by omega)
      (by convert hL1 using 2; ring) (by convert hL2 using 2; ring) (by convert hR3 using 2; ring) (by convert hR4 using 2; ring)
      (by convert hB2 using 2; ring) (by convert hB3 using 2; ring) (by convert hT1 using 2; ring) (by convert hT4 using 2; ring)
    have mx : ∀ a b : ℕ, (a:ℝ) ≤ ((max a b : ℕ) : ℝ) ∧ (b:ℝ) ≤ ((max a b : ℕ) : ℝ) := fun a b => ⟨by exact_mod_cast le_max_left a b, by exact_mod_cast le_max_right a b⟩
    have sL := (edge_sound h (c := C.α p) (m := -p.s) (by omega) (by omega) b5 (fun _ => by omega) (by simp only [ite_true]; omega) (by omega)
      (hd_of (σ := if true = true then -(te:ℝ) else te) (le_trans (by convert hL2 using 2; ring) (mx dL1 dL2).2)
        (le_trans (by simp only [ite_true]; convert hL1 using 2; rw [e1]; push_cast; ring) (mx dL1 dL2).1)) _ _ _ _ eL).1 rfl
    have sR := (edge_sound h (c := C.α p + l) (m := -p.s) (by omega) (by omega) b6 (fun _ => by omega) (by simp only [ite_true]; omega) (by omega)
      (hd_of (σ := if true = true then -(te:ℝ) else te) (le_trans (by convert hR3 using 2; ring) (mx dR3 dR4).1)
        (le_trans (by simp only [ite_true]; convert hR4 using 2; rw [e2]; push_cast; ring) (mx dR3 dR4).2)) _ _ _ _ eR).2 rfl
    have sB := (edge_sound h (c := C.β p) (m := p.s) (by omega) (by omega) b7 (fun q => by cases q) (by simp only [Bool.false_eq_true, ite_false]; omega) (by omega)
      (hd_of (σ := if false = true then -(te:ℝ) else te) (le_trans (by convert hB2 using 2; ring) (mx dB2 dB3).1)
        (le_trans (by simp only [Bool.false_eq_true, ite_false]; convert hB3 using 2; push_cast; ring) (mx dB2 dB3).2)) _ _ _ _ eB).1 rfl
    have sT := (edge_sound h (c := C.β p + l) (m := p.s) (by omega) (by omega) b8 (fun q => by cases q) (by simp only [Bool.false_eq_true, ite_false]; omega) (by omega)
      (hd_of (σ := if false = true then -(te:ℝ) else te) (le_trans (by convert hT1 using 2; ring) (mx dT1 dT4).1)
        (le_trans (by simp only [Bool.false_eq_true, ite_false]; convert hT4 using 2; rw [e1, e2]; push_cast; ring) (mx dT1 dT4).2)) _ _ _ _ eT).2 rfl
    have M1 := m2_eq h (x := x2 - te) (y := y2 + ee) (by omega) (by omega)
    have M3 := m2_eq h (x := x2 + ee) (y := y2 + te) (by omega) (by omega)
    have M2 := m2_eq h (x := x2) (y := y2) (by omega) (by omega)
    have M4 := m2_eq h (x := x2 + ee - te) (y := y2 + ee + te) (by omega) (by omega)
    rw [Nat.add_zero] at sL sR sB sT
    rw [show y2 + te + ee = y2 + ee + te by omega] at sR
    rw [show x2 - te + ee = x2 + ee - te by omega] at sT
    rw [← M1, ← M2, ← M3, ← M4] at rR
    generalize (∫ q in sq (C.α p) (C.β p) p.s l, gd T.s T.dens q.1 q.2) = I0 at *
    generalize (∫ y in (y2:ℝ)..(y2 + ee : ℕ), GG T.s T.dens (C.α p + -p.s * y) y) = I1 at *
    generalize (∫ y in ((y2 + te : ℕ) : ℝ)..(y2 + ee + te : ℕ), GG T.s T.dens (C.α p + l + -p.s * y) y) = I2 at *
    generalize (∫ x in (x2:ℝ)..(x2 + ee : ℕ), GG T.s T.dens (C.β p + p.s * x) x) = I3 at *
    generalize (∫ x in ((x2 - te : ℕ) : ℝ)..(x2 + ee - te : ℕ), GG T.s T.dens (C.β p + l + p.s * x) x) = I4 at *
    generalize m2 T (x2 - te) (y2 + ee) = n1 at *
    generalize m2 T (x2 + ee) (y2 + te) = n3 at *
    generalize m2 T x2 y2 = n2 at *
    generalize m2 T (x2 + ee - te) (y2 + ee + te) = n4 at *
    generalize at' T.c3 T.s ((x2 - te) / U) ((y2 + ee) / U) = k1 at *
    generalize at' T.c3 T.s (x2 / U) (y2 / U) = k2 at *
    generalize at' T.c3 T.s ((x2 + ee) / U) ((y2 + te) / U) = k3 at *
    generalize at' T.c3 T.s ((x2 + ee - te) / U) ((y2 + ee + te) / U) = k4 at *
    subst e
    simp only [Coef.val, Acc.ev, hts] at *
    push_cast at *
    generalize C.α p = α at *
    generalize C.β p = β at *
    generalize p.s = τ at *
    linarith
  · exact absurd e (by simp)
end SqCover
