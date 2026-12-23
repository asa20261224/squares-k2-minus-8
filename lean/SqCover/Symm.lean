import SqCover.Bound
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
/-! The measure does not change under the symmetries of the container. -/
namespace SqCover
open MeasureTheory Set

/-- the symmetries of the tables -/
structure TabSym (T : Tab) : Prop where
  s : T.s = 12 * T.K + 48
  sym : ∀ i < T.s, ∀ k < T.s, at' T.g T.s i k = at' T.g T.s k i
  g : ∀ i < T.s, ∀ k < T.s, at' T.g T.s (T.s - 1 - i) k = at' T.g T.s i k
  l0 : ∀ k < T.s, at' T.ld T.s 0 k = 0
  lI : ∀ I < T.K, 0 < I → ∀ k < T.s, at' T.ld T.s (T.K - I) k = at' T.ld T.s I k
  lk : ∀ I < T.K, ∀ k < T.s, at' T.ld T.s I (T.s - 1 - k) = at' T.ld T.s I k

theorem ae_not_grid : ∀ᵐ x : ℝ, ∀ k : ℕ, x ≠ k * 4194304 := by
  rw [ae_all_iff]; intro k
  exact Measure.ae_ne volume _

theorem cel_reflect {n : ℕ} {x : ℝ} (h0 : 0 < x) (h1 : x ≤ n * 4194304) (h : ∀ k : ℕ, x ≠ k * 4194304) :
    0 < n * 4194304 - x ∧ n * 4194304 - x ≤ n * 4194304 ∧ cel (n * 4194304 - x) = n - 1 - cel x := by
  have hc := cel_spec h0
  have hl := cel_lt h0 h1
  have h2 : x < (cel x + 1) * 4194304 := lt_of_le_of_ne hc.2 (by have := h (cel x + 1); push_cast at this; exact this)
  have h3 : x < n * 4194304 := lt_of_le_of_ne h1 (h n)
  refine ⟨by linarith, by linarith, cel_eq ?_ ?_⟩
  · have : ((n - 1 - cel x : ℕ) : ℝ) = n - 1 - cel x := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; linarith
  · have : ((n - 1 - cel x : ℕ) : ℝ) = n - 1 - cel x := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]; linarith [hc.1]

theorem stp_reflect (n : ℕ) (a : ℕ → ℝ) {x : ℝ} (h : ∀ k : ℕ, x ≠ k * 4194304) : stp n a (n * 4194304 - x) = stp n (fun k => a (n - 1 - k)) x := by
  unfold stp
  by_cases hx : 0 < x ∧ x ≤ n * 4194304
  · obtain ⟨r1, r2, r3⟩ := cel_reflect hx.1 hx.2 h
    simp only [hx, r1, r2, r3, and_self, ite_true]
  · have : ¬ (0 < n * 4194304 - x ∧ n * 4194304 - x ≤ n * 4194304) := by
      intro hh; apply hx
      have h0 := h 0; have hn := h n
      push_cast at h0
      refine ⟨lt_of_le_of_ne (by linarith [hh.2]) (by simpa using Ne.symm h0), by linarith [hh.1]⟩
    simp only [hx, this, ite_false]

variable {T : Tab}

theorem lnd_reflect (h : TabSym T) {I : ℕ} (hI : I < T.K) : ∀ᵐ x : ℝ, T.lnd I (T.s * 4194304 - x) = T.lnd I x := by
  filter_upwards [ae_not_grid] with x hx
  unfold Tab.lnd
  rw [stp_reflect _ _ hx]
  unfold stp
  split_ifs with hc
  · simp only; rw [h.lk I hI _ (cel_lt hc.1 hc.2)]
  · rfl

theorem lnd_line (h : TabSym T) {I : ℕ} (hI : I < T.K) (h0 : 0 < I) : T.lnd (T.K - I) = T.lnd I := by
  funext x; unfold Tab.lnd stp
  split_ifs with hc
  · simp only; rw [h.lI I hI h0 _ (cel_lt hc.1 hc.2)]
  · rfl
theorem lnd_zero (h : TabSym T) : T.lnd 0 = 0 := by
  funext x; unfold Tab.lnd stp
  split_ifs with hc
  · simp only; rw [h.l0 _ (cel_lt hc.1 hc.2)]; simp
  · rfl

/-- reflection in the vertical axis of the container -/
def refl (N : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (N - q.1, q.2)

theorem mp_sub (N : ℝ) : MeasurePreserving (fun x : ℝ => N - x) volume volume := by
  have h : MeasurePreserving (fun x : ℝ => -x) volume volume := ⟨measurable_neg, by simpa using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
  simpa [sub_eq_add_neg, Function.comp_def] using (measurePreserving_add_left (volume : Measure ℝ) N).comp h
theorem me_sub (N : ℝ) : MeasurableEmbedding (fun x : ℝ => N - x) := (Homeomorph.subLeft N).measurableEmbedding
theorem mp_refl (N : ℝ) : MeasurePreserving (refl N) volume volume := by
  rw [Measure.volume_eq_prod]; exact (mp_sub N).prod (MeasurePreserving.id volume)
theorem me_refl (N : ℝ) : MeasurableEmbedding (refl N) := ((Homeomorph.subLeft N).prodCongr (Homeomorph.refl ℝ)).measurableEmbedding

theorem gd_reflect (h : TabSym T) : ∀ᵐ q : ℝ × ℝ, gd T.s T.dens (refl (T.s * 4194304) q).1 (refl (T.s * 4194304) q).2 = gd T.s T.dens q.1 q.2 := by
  rw [Measure.volume_eq_prod]
  have := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae ae_not_grid
  filter_upwards [this] with q hq
  unfold gd refl
  simp only
  rw [stp_reflect _ _ hq]
  unfold stp
  split_ifs with h1 h2
  · unfold Tab.dens; simp only; rw [h.g _ (cel_lt h1.1 h1.2) _ (cel_lt h2.1 h2.2)]
  · rfl
  · rfl

theorem pos_reflect (h : TabSym T) {I : ℕ} (hI : I ≤ T.K) : T.s * 4194304 - pos I = pos (T.K - I) := by
  unfold pos ci; rw [h.s]; push_cast [Nat.cast_sub hI]; ring

/-- the measure is invariant under reflection -/
theorem mass_refl (h : TabSym T) {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) : T.mass (refl (T.s * 4194304) ⁻¹' Q) = T.mass Q := by
  have e1 : ∫ q in refl (T.s * 4194304) ⁻¹' Q, gd T.s T.dens q.1 q.2 = ∫ q in Q, gd T.s T.dens q.1 q.2 := by
    rw [← (mp_refl (T.s * 4194304)).setIntegral_preimage_emb (me_refl _) (fun q => gd T.s T.dens q.1 q.2) Q]
    refine setIntegral_congr_ae (hQ.preimage (me_refl _).measurable) ?_
    filter_upwards [gd_reflect h] with q hq _
    exact hq.symm
  have v0 : ∀ S : Set (ℝ × ℝ), T.vert S 0 = 0 := by intro S; unfold Tab.vert; rw [lnd_zero h]; simp
  have e2 : ∑ I ∈ Finset.range T.K, T.vert (refl (T.s * 4194304) ⁻¹' Q) I = ∑ I ∈ Finset.range T.K, T.vert Q I := by
    rcases hK : T.K with _ | k
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ', v0, v0, ← Finset.sum_range_reflect (fun j => T.vert Q (j + 1))]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj := Finset.mem_range.1 hj
      have e : k - 1 - j + 1 = T.K - (j + 1) := by omega
      rw [e]
      unfold Tab.vert
      rw [lnd_line h (by omega) (by omega), ← pos_reflect h (by omega)]
      rfl
  have e3 : ∀ I ∈ Finset.range T.K, T.hori (refl (T.s * 4194304) ⁻¹' Q) I = T.hori Q I := by
    intro I hI
    unfold Tab.hori
    rw [← (mp_sub (T.s * 4194304)).setIntegral_preimage_emb (me_sub _) (T.lnd I) {x | (x, pos I) ∈ Q}]
    refine setIntegral_congr_ae ((measurable_hsec hQ _).preimage (me_sub _).measurable) ?_
    filter_upwards [lnd_reflect h (Finset.mem_range.1 hI)] with x hx _
    exact hx.symm
  unfold Tab.mass
  rw [e1, e2, Finset.sum_congr rfl e3]

/-- the measure is invariant under the exchange of the coordinates -/
theorem mass_swap (h : TabSym T) (Q : Set (ℝ × ℝ)) : T.mass (Prod.swap ⁻¹' Q) = T.mass Q := by
  have e1 : ∫ q in Prod.swap ⁻¹' Q, gd T.s T.dens q.1 q.2 = ∫ q in Q, gd T.s T.dens q.1 q.2 := by
    have mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    rw [← mp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding (fun q => gd T.s T.dens q.1 q.2) Q]
    congr 1; funext q
    exact gd_symm (fun i hi k hk => by unfold Tab.dens; rw [h.sym i hi k hk]) _ _
  unfold Tab.mass
  rw [e1]
  have a : ∀ I, T.vert (Prod.swap ⁻¹' Q) I = T.hori Q I := fun I => rfl
  have b : ∀ I, T.hori (Prod.swap ⁻¹' Q) I = T.vert Q I := fun I => rfl
  simp only [a, b]; ring
end SqCover
