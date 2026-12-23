import SqCover.Unit
import SqCover.Packing
/-! From measures to packings: a packing of `n` unit squares in a square of side less than `K` contradicts a measure of total mass below `n`. -/
namespace SqCover
open MeasureTheory Set

/-- a slightly smaller square with slope in `[-1,1]`, not zero, fits into a square with direction `(C,S)` and side `l` -/
theorem exists_slope {C S l : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (hl : 12 * 4194304 < l) : ∃ σ : ℝ, σ ≠ 0 ∧ -1 ≤ σ ∧ σ ≤ 1 ∧
    ∀ x y : ℝ, |x + σ * y| ≤ ell σ / 2 → |y - σ * x| ≤ ell σ / 2 → |x * C + y * S| < l / 2 ∧ |y * C - x * S| < l / 2 := by
  -- an axis parallel square contains a slightly rotated one
  have flat : ∃ σ : ℝ, σ ≠ 0 ∧ -1 ≤ σ ∧ σ ≤ 1 ∧ ∀ x y : ℝ, |x + σ * y| ≤ ell σ / 2 → |y - σ * x| ≤ ell σ / 2 → |x| < l / 2 ∧ |y| < l / 2 := by
    obtain ⟨τ, t0, t1, t2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ (1 + τ) * (12 * 4194304) < l := by
      refine ⟨min 1 ((l - 12 * 4194304) / (24 * 4194304)), lt_min one_pos (div_pos (by linarith) (by norm_num)), min_le_left _ _, ?_⟩
      have := min_le_right 1 ((l - 12 * 4194304) / (24 * 4194304))
      have e : (l - 12 * 4194304) / (24 * 4194304) * (12 * 4194304) = (l - 12 * 4194304) / 2 := by field_simp; norm_num
      nlinarith
    refine ⟨τ, t0.ne', by linarith, t1, fun x y h1 h2 => ?_⟩
    have hp : 0 < 1 + τ ^ 2 := by positivity
    have hsq := ell_sq τ
    have he := ell_pos τ
    -- `ell τ ≤ 12 U (1 + τ²)`
    have hle : ell τ ≤ 12 * 4194304 * (1 + τ ^ 2) := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos hp (by norm_num : (0:ℝ) < 12 * 4194304)]
    have key : ∀ z : ℝ, z * (1 + τ ^ 2) ≤ ell τ / 2 * (1 + τ) → z < l / 2 := by
      intro z hz
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hp.le, mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 1 + τ), mul_lt_mul_of_pos_right t2 hp]
    rw [abs_le] at h1 h2
    constructor <;> rw [abs_lt] <;> constructor
    · have := key (-x) (by nlinarith [mul_nonneg t0.le (by linarith [h2.2] : 0 ≤ ell τ / 2 - (y - τ * x))]); linarith
    · exact key x (by nlinarith [mul_nonneg t0.le (by linarith [h2.1] : 0 ≤ ell τ / 2 + (y - τ * x))])
    · have := key (-y) (by nlinarith [mul_nonneg t0.le (by linarith [h1.1] : 0 ≤ ell τ / 2 + (x + τ * y))]); linarith
    · exact key y (by nlinarith [mul_nonneg t0.le (by linarith [h1.2] : 0 ≤ ell τ / 2 - (x + τ * y))])
  have el : ∀ {a b : ℝ}, a ≠ 0 → a ^ 2 + b ^ 2 = 1 → |a| * (ell (b / a) / 2) = 6 * 4194304 := by
    intro a b ha hab
    have : √(1 + (b / a) ^ 2) = 1 / |a| := by
      rw [show 1 + (b / a) ^ 2 = (1 / |a|) ^ 2 by rw [div_pow, one_div, inv_pow, sq_abs]; field_simp; exact hab]
      exact Real.sqrt_sq (by positivity)
    unfold ell; rw [this]
    have : |a| ≠ 0 := abs_ne_zero.2 ha
    field_simp; norm_num
  by_cases hC : C = 0
  · obtain ⟨σ, h0, h1, h2, h3⟩ := flat
    refine ⟨σ, h0, h1, h2, fun x y a b => ?_⟩
    obtain ⟨k1, k2⟩ := h3 x y a b
    have hS : |S| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; rw [hC] at hCS; linarith
    rw [hC]; simp only [mul_zero, zero_add, zero_sub, abs_neg, abs_mul, hS, mul_one]
    exact ⟨k2, k1⟩
  by_cases hS : S = 0
  · obtain ⟨σ, h0, h1, h2, h3⟩ := flat
    refine ⟨σ, h0, h1, h2, fun x y a b => ?_⟩
    obtain ⟨k1, k2⟩ := h3 x y a b
    have hC : |C| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; rw [hS] at hCS; linarith
    rw [hS]; simp only [mul_zero, add_zero, sub_zero, abs_mul, hC, mul_one]
    exact ⟨k1, k2⟩
  have hC' : 0 < |C| := abs_pos.2 hC
  have hS' : 0 < |S| := abs_pos.2 hS
  rcases le_total |S| |C| with h | h
  · have hb : |S / C| ≤ 1 := by rw [abs_div]; exact (div_le_one hC').2 h
    refine ⟨S / C, div_ne_zero hS hC, (abs_le.1 hb).1, (abs_le.1 hb).2, fun x y a b => ?_⟩
    have a' := mul_le_mul_of_nonneg_left a hC'.le
    have b' := mul_le_mul_of_nonneg_left b hC'.le
    rw [el hC hCS, ← abs_mul] at a' b'
    rw [show C * (x + S / C * y) = x * C + y * S by field_simp] at a'
    rw [show C * (y - S / C * x) = y * C - x * S by field_simp] at b'
    exact ⟨by linarith, by linarith⟩
  · have hb : |-C / S| ≤ 1 := by rw [abs_div, abs_neg]; exact (div_le_one hS').2 h
    refine ⟨-C / S, div_ne_zero (neg_ne_zero.2 hC) hS, (abs_le.1 hb).1, (abs_le.1 hb).2, fun x y a b => ?_⟩
    have a' := mul_le_mul_of_nonneg_left a hS'.le
    have b' := mul_le_mul_of_nonneg_left b hS'.le
    rw [el hS (by rw [neg_sq]; linarith), ← abs_mul] at a' b'
    rw [show S * (x + -C / S * y) = -(y * C - x * S) by field_simp; ring, abs_neg] at a'
    rw [show S * (y - -C / S * x) = x * C + y * S by field_simp; ring] at b'
    exact ⟨by linarith, by linarith⟩

theorem isOpen_strict (c : ℝ × ℝ) (θ : ℝ) :
    IsOpen {q : ℝ × ℝ | |(q.1 - c.1) * Real.cos θ + (q.2 - c.2) * Real.sin θ| < 1 / 2 ∧ |(q.2 - c.2) * Real.cos θ - (q.1 - c.1) * Real.sin θ| < 1 / 2} := by
  have h1 : Continuous fun q : ℝ × ℝ => |(q.1 - c.1) * Real.cos θ + (q.2 - c.2) * Real.sin θ| := by fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => |(q.2 - c.2) * Real.cos θ - (q.1 - c.1) * Real.sin θ| := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem strict_subset_interior (c : ℝ × ℝ) (θ : ℝ) :
    {q : ℝ × ℝ | |(q.1 - c.1) * Real.cos θ + (q.2 - c.2) * Real.sin θ| < 1 / 2 ∧ |(q.2 - c.2) * Real.cos θ - (q.1 - c.1) * Real.sin θ| < 1 / 2}
      ⊆ interior (unitSquare c θ) := interior_maximal (fun _ hq => ⟨hq.1.le, hq.2.le⟩) (isOpen_strict c θ)

/-- masses of disjoint sets add up to at most the mass of a set that contains them -/
theorem mass_sum_le {T : Tab} {ι : Type*} [Fintype ι] {S : ι → Set (ℝ × ℝ)} {Q : Set (ℝ × ℝ)} (mS : ∀ i, MeasurableSet (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hs : ∀ i, S i ⊆ Q) : ∑ i, T.mass (S i) ≤ T.mass Q := by
  have gen : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (A : ι → Set α) (B : Set α), Integrable f μ → (∀ x, 0 ≤ f x) → (∀ i, MeasurableSet (A i)) →
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) → (∀ i, A i ⊆ B) → ∑ i, ∫ x in A i, f x ∂μ ≤ ∫ x in B, f x ∂μ := by
    intro α _ μ f A B hf h0 mA dA sA
    rw [← integral_biUnion_finset Finset.univ (fun i _ => mA i) (fun i _ j _ hij => dA i j hij) (fun i _ => hf.integrableOn)]
    apply setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall h0)
    exact Filter.Eventually.of_forall (iUnion₂_subset fun i _ => sA i)
  unfold Tab.mass
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (f := fun i I => T.vert (S i) I), Finset.sum_comm (f := fun i I => T.hori (S i) I)]
  have g1 := gen volume (fun q : ℝ × ℝ => gd T.s T.dens q.1 q.2) S Q (integrable_gd _ _) (fun q => gd_nonneg T.dens_nonneg _ _) mS hd hs
  have g2 : ∑ I ∈ Finset.range T.K, ∑ i, T.vert (S i) I ≤ ∑ I ∈ Finset.range T.K, T.vert Q I := Finset.sum_le_sum fun I _ =>
    gen volume (T.lnd I) (fun i => {y | (pos I, y) ∈ S i}) {y | (pos I, y) ∈ Q} (integrable_lnd I) (lnd_nonneg I) (fun i => measurable_vsec (mS i) _)
      (fun i j hij => (hd i j hij).preimage _) (fun i y hy => hs i hy)
  have g3 : ∑ I ∈ Finset.range T.K, ∑ i, T.hori (S i) I ≤ ∑ I ∈ Finset.range T.K, T.hori Q I := Finset.sum_le_sum fun I _ =>
    gen volume (T.lnd I) (fun i => {x | (x, pos I) ∈ S i}) {x | (x, pos I) ∈ Q} (integrable_lnd I) (lnd_nonneg I) (fun i => measurable_hsec (mS i) _)
      (fun i j hij => (hd i j hij).preimage _) (fun i y hy => hs i hy)
  linarith

/-- the interior of the container -/
def inner (K : ℕ) : Set (ℝ × ℝ) := Ioo (24 * 4194304 : ℝ) ((12 * (K:ℝ) + 24) * 4194304) ×ˢ Ioo (24 * 4194304 : ℝ) ((12 * (K:ℝ) + 24) * 4194304)

/-- A packing in a square of side `L < K` gives disjoint squares of side 12 cells in the container of the tables. -/
theorem packing_bound {T : Tab} (hy : TabSym T) {n : ℕ} (hq : Quarter T)
    (hm : T.mass (inner T.K) < n * (144 * T.sc * 4194304 ^ 2)) {L : ℝ} (hL : Packs n L) : (T.K : ℝ) ≤ L := by
  by_contra hlt; push Not at hlt
  obtain ⟨c, θ, hin, hdis⟩ := hL
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : 0 ≤ T.mass (inner T.K) := by
        unfold Tab.mass
        have := integral_nonneg (μ := volume.restrict (inner T.K)) (f := fun q : ℝ × ℝ => gd T.s T.dens q.1 q.2) (fun q => gd_nonneg T.dens_nonneg _ _)
        have := Finset.sum_nonneg (fun I (_ : I ∈ Finset.range T.K) => vert_nonneg (T := T) (inner T.K) I)
        have := Finset.sum_nonneg (fun I (_ : I ∈ Finset.range T.K) => hori_nonneg (T := T) (inner T.K) I)
        positivity
      simp at hm; linarith
    · exact h0
  have hL0 : 0 < L := by
    let i : Fin n := ⟨0, hn⟩
    by_contra hneg; push Not at hneg
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    have p1 : ((c i).1 + Real.cos (θ i) / 2, (c i).2 + Real.sin (θ i) / 2) ∈ unitSquare (c i) (θ i) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> rw [abs_le] <;> constructor <;> nlinarith
    have p2 : ((c i).1 - Real.cos (θ i) / 2, (c i).2 - Real.sin (θ i) / 2) ∈ unitSquare (c i) (θ i) := by
      refine ⟨?_, ?_⟩ <;> simp only <;> rw [abs_le] <;> constructor <;> nlinarith
    have q1 := hin i p1; have q2 := hin i p2
    have c0 : Real.cos (θ i) = 0 := by linarith [q1.1.1, q1.1.2, q2.1.1, q2.1.2]
    have s0 : Real.sin (θ i) = 0 := by linarith [q1.2.1, q1.2.2, q2.2.1, q2.2.2]
    rw [c0, s0] at hcs; norm_num at hcs
  -- the scaling
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 12 * 4194304 * T.K / L := ⟨_, rfl⟩
  have hlam1 : 12 * 4194304 < lam := by rw [hlam, lt_div_iff₀ hL0]; nlinarith
  have hlam0 : 0 < lam := by linarith
  have hlamL : lam * L = 12 * 4194304 * T.K := by rw [hlam]; field_simp
  choose σ s0 s1 s2 s3 using fun i => exists_slope (C := Real.cos (θ i)) (S := Real.sin (θ i)) (Real.cos_sq_add_sin_sq _) hlam1
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 - 24 * 4194304) / lam, (q.2 - 24 * 4194304) / lam)
  let S : Fin n → Set (ℝ × ℝ) := fun i => std (24 * 4194304 + lam * (c i).1, 24 * 4194304 + lam * (c i).2) (σ i)
  have hψ : ∀ i, ∀ q ∈ S i, ψ q ∈ interior (unitSquare (c i) (θ i)) := by
    intro i q hq
    apply strict_subset_interior
    obtain ⟨a, b⟩ := mem_std.1 hq
    obtain ⟨k1, k2⟩ := s3 i _ _ a b
    simp only [ψ, mem_ofPred_eq]
    have e1 : (q.1 - 24 * 4194304) / lam - (c i).1 = (q.1 - (24 * 4194304 + lam * (c i).1)) / lam := by field_simp; ring
    have e2 : (q.2 - 24 * 4194304) / lam - (c i).2 = (q.2 - (24 * 4194304 + lam * (c i).2)) / lam := by field_simp; ring
    rw [e1, e2]
    constructor
    · rw [show ∀ a b C S : ℝ, a / lam * C + b / lam * S = (a * C + b * S) / lam from fun a b C S => by ring, abs_div, abs_of_pos hlam0, div_lt_iff₀ hlam0]; linarith
    · rw [show ∀ a b C S : ℝ, b / lam * C - a / lam * S = (b * C - a * S) / lam from fun a b C S => by ring, abs_div, abs_of_pos hlam0, div_lt_iff₀ hlam0]; linarith
  have hSin : ∀ i, S i ⊆ inner T.K := by
    intro i q hq
    have h1 := interior_mono (hin i) (hψ i q hq)
    rw [interior_prod_eq, interior_Icc] at h1
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h1
    simp only [ψ] at h1 h2 h3 h4
    rw [lt_div_iff₀ hlam0] at h1 h3
    rw [div_lt_iff₀ hlam0] at h2 h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hSd : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q h1 h2
    exact Set.disjoint_left.1 (hdis i j hij) (hψ i q h1) (hψ j q h2)
  have hone : ∀ i, 144 * T.sc * 4194304 ^ 2 ≤ T.mass (S i) := fun i =>
    unit_square hy hq (s0 i) (s1 i) (s2 i) (fun q hq => by have := hSin i hq; exact ⟨⟨this.1.1.le, this.1.2.le⟩, this.2.1.le, this.2.2.le⟩)
  have hsum := mass_sum_le (T := T) (S := S) (Q := inner T.K) (fun i => measurable_std _ _) hSd hSin
  have hlow : ∑ _i : Fin n, (144 * T.sc * 4194304 ^ 2 : ℝ) ≤ ∑ i, T.mass (S i) := Finset.sum_le_sum fun i _ => hone i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  linarith
end SqCover
