import SqCover.Symm
/-! Comparison of the measures of two tables under a translation by whole unit squares. -/
namespace SqCover
open MeasureTheory Set

theorem sum_shift_le {K K' m : ℕ} {f : ℕ → ℝ} (hf : ∀ I, 0 ≤ f I) : ∑ I ∈ Finset.range K', (if I + m < K then f (I + m) else 0) ≤ ∑ I ∈ Finset.range K, f I := by
  rw [← Finset.sum_filter]
  have e : ∑ I ∈ (Finset.range K').filter (fun I => I + m < K), f (I + m) = ∑ J ∈ ((Finset.range K').filter (fun I => I + m < K)).image (fun I => I + m), f J := by
    rw [Finset.sum_image]
    intro a _ b _ h
    simpa using h
  rw [e]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
  intro J hJ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hJ ⊢
  obtain ⟨I, ⟨_, h⟩, rfl⟩ := hJ
  exact h

theorem mp_add (a : ℝ) : MeasurePreserving (fun x : ℝ => x + a) volume volume := measurePreserving_add_right volume a
theorem me_add (a : ℝ) : MeasurableEmbedding (fun x : ℝ => x + a) := (Homeomorph.addRight a).measurableEmbedding
/-- translation -/
def shf (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + a, q.2 + b)
theorem mp_shf (a b : ℝ) : MeasurePreserving (shf a b) volume volume := by rw [Measure.volume_eq_prod]; exact (mp_add a).prod (mp_add b)
theorem me_shf (a b : ℝ) : MeasurableEmbedding (shf a b) := ((Homeomorph.addRight a).prodCongr (Homeomorph.addRight b)).measurableEmbedding

/-- lines of two tables -/
theorem line_shift {T T' : Tab} {I J : ℕ} {S : Set ℝ} (mS : MeasurableSet S) (b : ℝ)
    (h : ∀ y : ℝ, (∀ k : ℕ, y ≠ k * 4194304) → y + b ∈ S → T'.lnd I y ≤ T.lnd J (y + b)) :
    ∫ y in (fun y => y + b) ⁻¹' S, T'.lnd I y ≤ ∫ y in S, T.lnd J y := by
  rw [← (mp_add b).setIntegral_preimage_emb (me_add b) (T.lnd J) S]
  have mS' : MeasurableSet ((fun y : ℝ => y + b) ⁻¹' S) := mS.preimage (me_add b).measurable
  refine integral_mono_ae (integrable_lnd I).integrableOn ((mp_add b).integrable_comp_of_integrable (integrable_lnd J)).integrableOn ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' mS']
  filter_upwards [ae_not_grid] with y hy hS
  exact h y hy hS

theorem mass_shift_le {T T' : Tab} {Q : Set (ℝ × ℝ)} (mQ : MeasurableSet Q) (m m' : ℕ)
    (hA : ∀ x y : ℝ, (∀ k : ℕ, x ≠ k * 4194304) → (∀ k : ℕ, y ≠ k * 4194304) → (x + 12 * m * 4194304, y + 12 * m' * 4194304) ∈ Q →
      gd T'.s T'.dens x y ≤ gd T.s T.dens (x + 12 * m * 4194304) (y + 12 * m' * 4194304))
    (hV : ∀ I < T'.K, ∀ y : ℝ, (∀ k : ℕ, y ≠ k * 4194304) → (pos (I + m), y + 12 * m' * 4194304) ∈ Q → T'.lnd I y ≤ T.lnd (I + m) (y + 12 * m' * 4194304))
    (hV0 : ∀ I < T'.K, T.K ≤ I + m → ∀ y, (pos (I + m), y) ∉ Q)
    (hH : ∀ I < T'.K, ∀ x : ℝ, (∀ k : ℕ, x ≠ k * 4194304) → (x + 12 * m * 4194304, pos (I + m')) ∈ Q → T'.lnd I x ≤ T.lnd (I + m') (x + 12 * m * 4194304))
    (hH0 : ∀ I < T'.K, T.K ≤ I + m' → ∀ x, (x, pos (I + m')) ∉ Q) :
    T'.mass (shf (12 * m * 4194304) (12 * m' * 4194304) ⁻¹' Q) ≤ T.mass Q := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 12 * m * 4194304 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 12 * m' * 4194304 := ⟨_, rfl⟩
  have pa : ∀ I, pos I + a = pos (I + m) := fun I => by unfold pos ci; rw [ha]; push_cast; ring
  have pb : ∀ I, pos I + b = pos (I + m') := fun I => by unfold pos ci; rw [hb]; push_cast; ring
  simp only [← ha, ← hb] at *
  have e1 : ∫ q in shf a b ⁻¹' Q, gd T'.s T'.dens q.1 q.2 ≤ ∫ q in Q, gd T.s T.dens q.1 q.2 := by
    rw [← (mp_shf a b).setIntegral_preimage_emb (me_shf a b) (fun q => gd T.s T.dens q.1 q.2) Q]
    have mS' : MeasurableSet (shf a b ⁻¹' Q) := mQ.preimage (me_shf a b).measurable
    refine integral_mono_ae (integrable_gd _ _).integrableOn ((mp_shf a b).integrable_comp_of_integrable (integrable_gd T.s T.dens)).integrableOn ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' mS']
    have a1 : ∀ᵐ q : ℝ × ℝ, ∀ k : ℕ, q.1 ≠ k * 4194304 := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae ae_not_grid
    have a2 : ∀ᵐ q : ℝ × ℝ, ∀ k : ℕ, q.2 ≠ k * 4194304 := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae ae_not_grid
    filter_upwards [a1, a2] with q h1 h2 hS
    exact hA q.1 q.2 h1 h2 hS
  have e2 : ∑ I ∈ Finset.range T'.K, T'.vert (shf a b ⁻¹' Q) I ≤ ∑ I ∈ Finset.range T.K, T.vert Q I := by
    refine le_trans (Finset.sum_le_sum fun I hI => ?_) (sum_shift_le (K' := T'.K) (m := m) (vert_nonneg (T := T) Q))
    have hI := Finset.mem_range.1 hI
    have es : {y : ℝ | (pos I, y) ∈ shf a b ⁻¹' Q} = (fun y => y + b) ⁻¹' {y | (pos (I + m), y) ∈ Q} := by
      ext y; simp only [mem_ofPred_eq, mem_preimage, shf, pa]
    unfold Tab.vert
    rw [es]
    split_ifs with h
    · exact line_shift (measurable_vsec mQ _) b (hV I hI)
    · have : {y | (pos (I + m), y) ∈ Q} = ∅ := by ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact hV0 I hI (by omega) y
      rw [this]; simp
  have e3 : ∑ I ∈ Finset.range T'.K, T'.hori (shf a b ⁻¹' Q) I ≤ ∑ I ∈ Finset.range T.K, T.hori Q I := by
    refine le_trans (Finset.sum_le_sum fun I hI => ?_) (sum_shift_le (K' := T'.K) (m := m') (hori_nonneg (T := T) Q))
    have hI := Finset.mem_range.1 hI
    have es : {x : ℝ | (x, pos I) ∈ shf a b ⁻¹' Q} = (fun x => x + a) ⁻¹' {x | (x, pos (I + m')) ∈ Q} := by
      ext y; simp only [mem_ofPred_eq, mem_preimage, shf, pb]
    unfold Tab.hori
    rw [es]
    split_ifs with h
    · exact line_shift (measurable_hsec mQ _) a (hH I hI)
    · have : {x | (x, pos (I + m')) ∈ Q} = ∅ := by ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact hH0 I hI (by omega) y
      rw [this]; simp
  unfold Tab.mass
  linarith
end SqCover
