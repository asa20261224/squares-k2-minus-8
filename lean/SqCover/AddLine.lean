import SqCover.Lines
/-! Soundness of `addLine`, `lines`, `wallX` and `wallY`. -/
namespace SqCover
open Real

theorem lineErr_aux {n : ℕ} {a p : ℕ → ℕ} {Φ : ℝ → ℝ} (h : Pwl n a p Φ) {z0 R : ℕ} {z : ℝ} (h1 : U ≤ z0) (h2 : z0 + 2 * U ≤ n * U) (hR : R ≤ U)
    (hz : |z - z0| ≤ R) :
    Φ z0 + a (z0 / U) * (z - z0) - max ((R - ((z0 / U + 1) * U - z0)) * (a (z0 / U) - a (z0 / U + 1)) : ℕ) ((R - (z0 - z0 / U * U)) * (a (z0 / U - 1) - a (z0 / U)) : ℕ) ≤ Φ z ∧
    Φ z ≤ Φ z0 + a (z0 / U) * (z - z0) + max ((R - ((z0 / U + 1) * U - z0)) * (a (z0 / U + 1) - a (z0 / U)) : ℕ) ((R - (z0 - z0 / U * U)) * (a (z0 / U) - a (z0 / U - 1)) : ℕ) := by
  have h1' : 4194304 ≤ z0 := h1
  have h2' : z0 + 2 * 4194304 ≤ n * 4194304 := h2
  have hk1 : 1 ≤ z0 / 4194304 := by omega
  have hk2 : z0 / 4194304 + 1 < n := by omega
  have e0 := h.nat (v := z0) (show z0 / 4194304 < n by omega)
  obtain ⟨k, hk⟩ : ∃ k, z0 / 4194304 = k := ⟨_, rfl⟩
  have b0 : k * 4194304 ≤ z0 := by omega
  have b1 : z0 ≤ (k + 1) * 4194304 := by omega
  change Φ z0 + a (z0 / 4194304) * (z - z0) - max ((R - ((z0 / 4194304 + 1) * U - z0)) * (a (z0 / 4194304) - a (z0 / 4194304 + 1)) : ℕ) ((R - (z0 - z0 / 4194304 * U)) * (a (z0 / 4194304 - 1) - a (z0 / 4194304)) : ℕ) ≤ Φ z ∧
    Φ z ≤ Φ z0 + a (z0 / 4194304) * (z - z0) + max ((R - ((z0 / 4194304 + 1) * U - z0)) * (a (z0 / 4194304 + 1) - a (z0 / 4194304)) : ℕ) ((R - (z0 - z0 / 4194304 * U)) * (a (z0 / 4194304) - a (z0 / 4194304 - 1)) : ℕ)
  have e1 := h.cell k (by omega) z0 (by exact_mod_cast b0) (by exact_mod_cast b1)
  rw [hk] at hk1 hk2 ⊢
  rw [abs_le] at hz
  have hR' : (R:ℝ) ≤ 4194304 := by exact_mod_cast hR
  have b0' : (k:ℝ) * 4194304 ≤ z0 := by exact_mod_cast b0
  have b1' : (z0:ℝ) ≤ (k + 1) * 4194304 := by exact_mod_cast b1
  have ku := h.kink_ub hk1 hk2 (x := z) (by linarith) (by linarith)
  have kl := h.kink_lb hk1 hk2 (x := z) (by linarith) (by linarith)
  have r1 : max 0 (z - (k + 1) * 4194304) ≤ (R - ((k + 1) * U - z0) : ℕ) := by
    rw [natdiff]; push_cast [Nat.cast_sub (show z0 ≤ (k + 1) * U from b1)]
    exact max_le_max le_rfl (by linarith)
  have r2 : max 0 (k * 4194304 - z) ≤ (R - (z0 - k * U) : ℕ) := by
    rw [natdiff]; push_cast [Nat.cast_sub (show k * U ≤ z0 from b0)]
    exact max_le_max le_rfl (by linarith)
  have key : ∀ d1 d2 : ℕ, max 0 (z - (k + 1) * 4194304) * (d1:ℝ) + max 0 (k * 4194304 - z) * (d2:ℝ)
      ≤ max (((R - ((k + 1) * U - z0)) * d1 : ℕ) : ℝ) (((R - (z0 - k * U)) * d2 : ℕ) : ℝ) := by
    intro d1 d2
    push_cast
    rcases le_total z (k * 4194304) with hc | hc
    · rw [max_eq_left (by linarith : z - (k + 1) * 4194304 ≤ 0), zero_mul, zero_add]
      exact (mul_le_mul_of_nonneg_right r2 (Nat.cast_nonneg _)).trans (le_max_right _ _)
    · rw [max_eq_left (by linarith : (k:ℝ) * 4194304 - z ≤ 0), zero_mul, add_zero]
      exact (mul_le_mul_of_nonneg_right r1 (Nat.cast_nonneg _)).trans (le_max_left _ _)
  constructor
  · have := key (a k - a (k + 1)) (a (k - 1) - a k)
    rw [e1]; push_cast at this ⊢; linarith
  · have := key (a (k + 1) - a k) (a k - a (k - 1))
    rw [e1]; push_cast at this ⊢; linarith

theorem lineErr_true (T : Tab) (I z R : ℕ) : lineErr T true I z R = max ((R - ((z / U + 1) * U - z)) * (at' T.ld T.s I (z / U) - at' T.ld T.s I (z / U + 1)))
    ((R - (z - z / U * U)) * (at' T.ld T.s I (z / U - 1) - at' T.ld T.s I (z / U))) := by
  simp only [lineErr, ite_true]
theorem lineErr_false (T : Tab) (I z R : ℕ) : lineErr T false I z R = max ((R - ((z / U + 1) * U - z)) * (at' T.ld T.s I (z / U + 1) - at' T.ld T.s I (z / U)))
    ((R - (z - z / U * U)) * (at' T.ld T.s I (z / U) - at' T.ld T.s I (z / U - 1))) := by
  simp only [lineErr, Bool.false_eq_true, ite_false]

theorem addV_val (C : Chart) (c : Coef) (I : ℕ) (a : ℤ) (e : End) (p : Pos) (l m : ℝ) :
    (c.addV I a e).val C p l m = c.val C p l m + a * (16777216 * vpos C p l m I e) := by
  rcases e with (_ | _) | _ | _ <;> simp only [Coef.addV, Coef.val, vpos, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring
theorem addH_val (C : Chart) (c : Coef) (I : ℕ) (a : ℤ) (e : End) (p : Pos) (l m : ℝ) :
    (c.addH I a e).val C p l m = c.val C p l m + a * (16777216 * hpos C p l m I e) := by
  rcases e with (_ | _) | _ | _ <;> simp only [Coef.addH, Coef.val, hpos, Pos.s, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring

/-- where an end lies on line `I` -/
noncomputable def epos (C : Chart) (p : Pos) (l m : ℝ) (vert : Bool) (I : ℕ) (e : End) : ℝ := if vert then vpos C p l m I e else hpos C p l m I e

theorem ends_val (C : Chart) (c : Coef) (I : ℕ) (a b : ℤ) (lo hi : End) (p : Pos) (l m : ℝ) (vert : Bool) :
    (if vert then (c.addV I a hi).addV I b lo else (c.addH I a hi).addH I b lo).val C p l m
      = c.val C p l m + a * (16777216 * epos C p l m vert I hi) + b * (16777216 * epos C p l m vert I lo) := by
  cases vert <;> simp only [Bool.false_eq_true, ite_true, ite_false, epos, addV_val, addH_val]

theorem addLine_sound {T : Tab} {C : Chart} {B : Box} {G : Geo} {c c' : Coef} {p : Pos} {s : ℝ} {Φ : ℕ → ℝ → ℝ}
    (hΦ : ∀ I < T.K, Pwl T.s (at' T.ld T.s I) (at' T.lz T.s I) (Φ I)) (h : B.At p s) {vert opt : Bool} {I : ℕ} {lo hi : End}
    (e : addLine T C B G vert opt I lo hi c = some c') :
    c'.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) ≤ c.val C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) +
      if I = 0 ∨ T.K ≤ I then 0 else 2 * 4194304 * 16777216 *
        max 0 (Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi) - Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo)) := by
  have hhi : |epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi - (if vert then vEnd C B G I hi else hEnd C B G I hi).1|
      ≤ (if vert then vEnd C B G I hi else hEnd C B G I hi).2 := by
    unfold epos; cases vert
    · exact hEnd_sound h G I hi
    · exact vEnd_sound h G I hi
  have hlo : |epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo - (if vert then vEnd C B G I lo else hEnd C B G I lo).1|
      ≤ (if vert then vEnd C B G I lo else hEnd C B G I lo).2 := by
    unfold epos; cases vert
    · exact hEnd_sound h G I lo
    · exact vEnd_sound h G I lo
  unfold addLine at e
  generalize (if vert then vEnd C B G I hi else hEnd C B G I hi) = qh at *
  generalize (if vert then vEnd C B G I lo else hEnd C B G I lo) = ql at *
  obtain ⟨zh, Rh⟩ := qh; obtain ⟨zl, Rl⟩ := ql
  simp only at e hhi hlo
  by_cases hI : I = 0 ∨ T.K ≤ I
  · simp only [hI, ite_true, Option.some.injEq] at e ⊢
    subst e; simp
  · simp only [hI, ite_false] at e ⊢
    have hP := hΦ I (by omega)
    have hpos : (0:ℝ) ≤ 2 * 4194304 * 16777216 * max 0 (Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi) - Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo)) :=
      mul_nonneg (by norm_num) (le_max_left _ _)
    by_cases h1 : opt = true ∧ zh ≤ zl
    · simp only [h1, and_self, ite_true, Option.some.injEq] at e; subst e; linarith
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at e
    by_cases h2 : U < Rh ∨ U < Rl ∨ zh < U ∨ zl < U ∨ T.s * U ≤ zh + 3 * U ∨ T.s * U ≤ zl + 3 * U
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at e; cases e
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at e
    push Not at h2
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
    have uh := (lineErr_aux hP (z0 := zh) (R := Rh) g3 (by omega) g1 hhi).1
    have ul := (lineErr_aux hP (z0 := zl) (R := Rl) g4 (by omega) g2 hlo).2
    rw [← lineErr_true] at uh
    rw [← lineErr_false] at ul
    have eh : (lAt T I zh : ℝ) = Φ I zh := (hP.nat (v := zh) (show zh / 4194304 < T.s by have : zh + 3 * 4194304 < T.s * 4194304 := g5; omega)).symm
    have el : (lAt T I zl : ℝ) = Φ I zl := (hP.nat (v := zl) (show zl / 4194304 < T.s by have : zl + 3 * 4194304 < T.s * 4194304 := g6; omega)).symm
    simp only [Option.some.injEq] at e
    subst e
    rw [ends_val]
    have hm := le_max_right 0 (Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi) - Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo))
    simp only [Coef.val]
    push_cast
    rw [eh, el]
    generalize max 0 (Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi) - Φ I (epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo)) = M at *
    generalize epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I hi = ph at *
    generalize epos C p (mix s G.l0 G.l1) (mix s G.m0 G.m1) vert I lo = pl at *
    generalize (lineErr T true I zh Rh : ℝ) = E1 at *
    generalize (lineErr T false I zl Rl : ℝ) = E2 at *
    generalize (at' T.ld T.s I (zh / U) : ℝ) = d1 at *
    generalize (at' T.ld T.s I (zl / U) : ℝ) = d2 at *
    linarith

/-- multiples of a constraint that holds for every square of the chart -/
theorem wallX_sound {C : Chart} {B : Box} {G : Geo} {c : Coef} {p : Pos} {l m : ℝ} (hC : C.Valid p) (hl : l ≤ ell p.s) :
    (wallX C B G c).val C p l m ≤ c.val C p l m := by
  unfold wallX
  split_ifs with h
  · rw [addV_val, addV_val]
    generalize ((c.cA * G.tm + c.cq).toNat / (2 * U * V)) * (2 * U) = k
    have h0 := hC.x0 h.1 h.2.1
    simp only [vpos, ite_true]
    have e : ((ci 0 * U : ℕ) : ℝ) = C.X := by unfold Chart.X; rw [h.2.1]
    rw [e]
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg k0 (by linarith : 0 ≤ p.a - (C.β p + p.s * C.X + l))]
  · exact le_rfl

theorem wallY_sound {C : Chart} {B : Box} {G : Geo} {c : Coef} {p : Pos} {l m : ℝ} (hC : C.Valid p) :
    (wallY C B G c).val C p l m ≤ c.val C p l m := by
  unfold wallY
  split_ifs with h
  · rw [addH_val, addH_val]
    generalize ((c.cB * G.tm - c.cr).toNat / (2 * U * V)) * (2 * U) = k
    have h0 := hC.y0 h.1 h.2.1
    simp only [hpos, Bool.false_eq_true, ite_false]
    have e : ((ci 0 * U : ℕ) : ℝ) = C.Y := by unfold Chart.Y; rw [h.2.1]
    rw [e]
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg k0 (by linarith : 0 ≤ C.α p - p.s * C.Y - p.b)]
  · exact le_rfl
end SqCover
