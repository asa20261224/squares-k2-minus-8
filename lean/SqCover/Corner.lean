import SqCover.EdgeSound
/-! The density near a corner, and the small rectangles that catch the errors there. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

theorem gd_le_c3 (h : TabOK T) {x y : ℕ} (hx : x < T.s * 4194304) (hy : y < T.s * 4194304) {ξ η : ℝ}
    (h1 : (x:ℝ) - 4194304 < ξ) (h2 : ξ ≤ x + 4194304) (h3 : (y:ℝ) - 4194304 < η) (h4 : η ≤ y + 4194304) :
    gd T.s T.dens ξ η ≤ at' T.c3 T.s (x / U) (y / U) := by
  rw [gd_eq]
  split_ifs with hc
  · obtain ⟨d1, d2, d3, d4⟩ := div_facts hx
    obtain ⟨e1, e2, e3, e4⟩ := div_facts hy
    have cx := cel_spec hc.1.1
    have cy := cel_spec hc.2.1
    have lx := cel_lt hc.1.1 hc.1.2
    have ly := cel_lt hc.2.1 hc.2.2
    unfold Tab.dens
    have r1 : x / 4194304 ≤ cel ξ + 1 := by
      have : ((x / 4194304 : ℕ) : ℝ) < cel ξ + 2 := by nlinarith
      have : x / 4194304 < cel ξ + 2 := by exact_mod_cast this
      omega
    have r2 : cel ξ ≤ x / 4194304 + 1 := by
      have : (cel ξ : ℝ) < (x / 4194304 : ℕ) + 2 := by nlinarith
      have : cel ξ < x / 4194304 + 2 := by exact_mod_cast this
      omega
    have r3 : y / 4194304 ≤ cel η + 1 := by
      have : ((y / 4194304 : ℕ) : ℝ) < cel η + 2 := by nlinarith
      have : y / 4194304 < cel η + 2 := by exact_mod_cast this
      omega
    have r4 : cel η ≤ y / 4194304 + 1 := by
      have : (cel η : ℝ) < (y / 4194304 : ℕ) + 2 := by nlinarith
      have : cel η < y / 4194304 + 2 := by exact_mod_cast this
      omega
    exact_mod_cast h.c3 _ d1 _ e1 _ lx _ ly r1 r2 r3 r4
  · exact Nat.cast_nonneg _

/-- the mass of a rectangle near a grid cell -/
theorem corner_int (h : TabOK T) {x y : ℕ} (hx : x < T.s * 4194304) (hy : y < T.s * 4194304) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h1 : (x:ℝ) - 4194304 ≤ a) (h2 : b ≤ x + 4194304) (h3 : (y:ℝ) - 4194304 ≤ c) (h4 : d ≤ y + 4194304) :
    ∫ q in Ioc a b ×ˢ Ioc c d, gd T.s T.dens q.1 q.2 ≤ at' T.c3 T.s (x / U) (y / U) * ((b - a) * (d - c)) := by
  have hm : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  have hv : (volume : Measure (ℝ × ℝ)) (Ioc a b ×ˢ Ioc c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  have hf : (volume : Measure (ℝ × ℝ)) (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by rw [hv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have key : ∫ q in Ioc a b ×ˢ Ioc c d, gd T.s T.dens q.1 q.2 ≤ ∫ _ in Ioc a b ×ˢ Ioc c d, ((at' T.c3 T.s (x / U) (y / U) : ℕ) : ℝ) := by
    apply setIntegral_mono_on (integrable_gd _ _).integrableOn (integrableOn_const hf) hm
    intro q hq
    exact gd_le_c3 h hx hy (h1.trans_lt hq.1.1) (hq.1.2.trans h2) (h3.trans_lt hq.2.1) (hq.2.2.trans h4)
  refine key.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Measure.real, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- a rectangle `[x - a, x] × [y - b, y]` or `[x, x + a] × [y, y + b]` -/
def crn (p : Prop) [Decidable p] (sx sy : Bool) (x y a b : ℝ) : Set (ℝ × ℝ) :=
  if p then (if sx then Ioc (x - a) x else Ioc x (x + a)) ×ˢ (if sy then Ioc (y - b) y else Ioc y (y + b))
  else (if sx then Ioc x (x + a) else Ioc (x - a) x) ×ˢ (if sy then Ioc y (y + b) else Ioc (y - b) y)

theorem measurable_crn (p : Prop) [Decidable p] (sx sy : Bool) (x y a b : ℝ) : MeasurableSet (crn p sx sy x y a b) := by
  unfold crn; split_ifs <;> exact measurableSet_Ioc.prod measurableSet_Ioc

theorem crn_int (h : TabOK T) {x y a b : ℕ} (hx : x < T.s * 4194304) (hy : y < T.s * 4194304) (ha : a ≤ 4194304) (hb : b ≤ 4194304) (p : Prop) [Decidable p] (sx sy : Bool) :
    ∫ q in crn p sx sy x y a b, gd T.s T.dens q.1 q.2 ≤ (at' T.c3 T.s (x / U) (y / U) * (a * b) : ℕ) := by
  have ha' : (a:ℝ) ≤ 4194304 := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 4194304 := by exact_mod_cast hb
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
  push_cast
  unfold crn
  split_ifs <;> refine (corner_int h hx hy (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)).trans (le_of_eq ?_) <;> ring
end SqCover
