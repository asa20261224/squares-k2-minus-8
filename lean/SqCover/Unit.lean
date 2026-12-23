import SqCover.Symm
import SqCover.Cover
import SqCover.Search
/-! Every unit square in the container has measure at least 1, if the searches of all charts succeed. -/
namespace SqCover
open MeasureTheory Set

theorem checkCell_sound {T : Tab} {R : Rule} {n : ℕ} {C : Chart} (h : checkCell T R n C.J C.J' = true) (h1 : C.tx = false → 1 ≤ C.J) (h2 : C.ty = false → 1 ≤ C.J') :
    search T R C n (startBox C) = true := by
  obtain ⟨tx, J, ty, J'⟩ := C
  simp only [checkCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h h1 h2
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  cases tx <;> cases ty
  · have := h1 rfl; have := h2 rfl
    rcases k4 with (k | k) | k
    · omega
    · omega
    · exact k
  · have := h1 rfl
    rcases k2 with k | k
    · omega
    · exact k
  · have := h2 rfl
    rcases k3 with k | k
    · omega
    · exact k
  · exact k1

/-- the square of side 12 cells with centre `c` and slope `σ` -/
noncomputable def std (c : ℝ × ℝ) (σ : ℝ) : Set (ℝ × ℝ) := sq (c.1 + σ * c.2 - ell σ / 2) (c.2 - σ * c.1 - ell σ / 2) σ (ell σ)

theorem mem_std {c : ℝ × ℝ} {σ : ℝ} {q : ℝ × ℝ} :
    q ∈ std c σ ↔ |(q.1 - c.1) + σ * (q.2 - c.2)| ≤ ell σ / 2 ∧ |(q.2 - c.2) - σ * (q.1 - c.1)| ≤ ell σ / 2 := by
  unfold std sq
  simp only [mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem measurable_std (c : ℝ × ℝ) (σ : ℝ) : MeasurableSet (std c σ) := measurable_sq _ _ _ _

theorem ell_neg (σ : ℝ) : ell (-σ) = ell σ := by unfold ell; rw [neg_sq]

theorem refl_std (N : ℝ) (c : ℝ × ℝ) (σ : ℝ) : refl N ⁻¹' std c σ = std (N - c.1, c.2) (-σ) := by
  ext q; rw [mem_preimage, mem_std, mem_std, ell_neg]; unfold refl; simp only
  rw [show N - q.1 - c.1 + σ * (q.2 - c.2) = -((q.1 - (N - c.1)) + -σ * (q.2 - c.2)) by ring, abs_neg,
    show q.2 - c.2 - σ * (N - q.1 - c.1) = q.2 - c.2 - -σ * (q.1 - (N - c.1)) by ring]
theorem swap_std (c : ℝ × ℝ) (σ : ℝ) : Prod.swap ⁻¹' std c σ = std (c.2, c.1) (-σ) := by
  ext q; rw [mem_preimage, mem_std, mem_std, ell_neg]; simp only [Prod.fst_swap, Prod.snd_swap]
  rw [show q.2 - c.1 + σ * (q.1 - c.2) = q.2 - c.1 - -σ * (q.1 - c.2) by ring, show q.1 - c.2 - σ * (q.2 - c.1) = q.1 - c.2 + -σ * (q.2 - c.1) by ring]
  exact and_comm

/-- the container in the coordinates of the tables -/
def cont (K : ℕ) : Set (ℝ × ℝ) := {q | (24 * 4194304 ≤ q.1 ∧ q.1 ≤ (12 * K + 24) * 4194304) ∧ (24 * 4194304 ≤ q.2 ∧ q.2 ≤ (12 * K + 24) * 4194304)}

theorem refl_cont (K : ℕ) : refl ((12 * K + 48) * 4194304) ⁻¹' cont K = cont K := by
  ext q; simp only [cont, refl, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
theorem swap_cont (K : ℕ) : Prod.swap ⁻¹' cont K = cont K := by
  ext q; simp only [cont, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]; exact and_comm

/-- The chart of a square with centre `c`, slope `τ` and `d = 12 cos θ`. Its leftmost corner has the abscissa `c.1 - (d + τ d) / 2`, its lowest corner the
ordinate `c.2 - (d + τ d) / 2`. -/
theorem chart_of (A B : ℕ) {c : ℝ × ℝ} {τ d : ℝ} (D : Dir τ d) (hX : 24 * 4194304 ≤ c.1 - (d + τ * d) / 2) (hY : 24 * 4194304 ≤ c.2 - (d + τ * d) / 2)
    (hA : c.1 + (d - τ * d) / 2 < (12 * A + 24) * 4194304) (hB : c.2 + (d - τ * d) / 2 < (12 * B + 24) * 4194304) :
    ∃ (C : Chart) (p : Pos), C.J < A ∧ C.J' < B ∧ (C.tx = false → 1 ≤ C.J) ∧ (C.ty = false → 1 ≤ C.J') ∧ C.Valid p ∧ (startBox C).Has p ∧
      C.α p = (c.1 - (d - τ * d) / 2) + τ * (c.2 - (d + τ * d) / 2) ∧ C.β p = (c.2 - (d + τ * d) / 2) - τ * (c.1 - (d - τ * d) / 2) ∧ p.s = τ ∧
      C.sq p = std c τ := by
  obtain ⟨C, p, c1, c2, c3, c4, v, w, ha, hb, hs⟩ := exists_chart (x2 := c.1 - (d - τ * d) / 2) (y2 := c.2 - (d + τ * d) / 2) A B D (by linarith) hY (by linarith) (by linarith)
  refine ⟨C, p, c1, c2, c3, c4, v, w, ha, hb, hs, ?_⟩
  unfold Chart.sq std; rw [ha, hb, hs, D.hd]
  congr 1 <;> ring

/-- the walls and the extreme corners -/
theorem corners_of {K : ℕ} {c : ℝ × ℝ} {τ d : ℝ} (D : Dir τ d) (hin : std c τ ⊆ cont K) :
    24 * 4194304 ≤ c.1 - (d + τ * d) / 2 ∧ 24 * 4194304 ≤ c.2 - (d + τ * d) / 2 := by
  have t0 := D.t0; have t1 := D.t1; have e0 := D.e0; have hd := D.hd; have ed := D.ed
  have a1 : (c.1 - (d - τ * d) / 2 - τ * d, c.2 - (d + τ * d) / 2 + d) ∈ std c τ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> rw [hd] <;> nlinarith [mul_nonneg t0.le e0.le]
  have a2 : (c.1 - (d - τ * d) / 2, c.2 - (d + τ * d) / 2) ∈ std c τ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> rw [hd] <;> nlinarith [mul_nonneg t0.le e0.le]
  have b1 := (hin a1).1.1
  have b2 := (hin a2).2.1
  exact ⟨by linarith, by linarith⟩

theorem exists_dir {τ : ℝ} (t0 : 0 < τ) (t1 : τ ≤ 1) : ∃ d, Dir τ d := by
  have hp : (1 + τ ^ 2) ≠ 0 := by positivity
  exact ⟨ell τ / (1 + τ ^ 2), Dir.mk' t0 t1 (by field_simp)⟩

/-- every square with positive slope whose centre lies in the lower left quarter of the container has measure at least 1 -/
def Quarter (T : Tab) : Prop := ∀ (c : ℝ × ℝ) (τ : ℝ), 0 < τ → τ ≤ 1 → std c τ ⊆ cont T.K → c.1 ≤ (24 + 6 * T.K) * 4194304 → c.2 ≤ (24 + 6 * T.K) * 4194304 →
  144 * T.sc * 4194304 ^ 2 ≤ T.mass (std c τ)

/-- the search proves it -/
theorem quarter {T : Tab} (h : TabOK T) {n : ℕ} (hc : ∀ J J', 2 * J ≤ T.K → 2 * J' ≤ T.K → checkCell T noSkip n J J' = true) : Quarter T := by
  intro c τ t0 t1 hin h1 h2
  obtain ⟨d, D⟩ := exists_dir t0 t1
  obtain ⟨b1, b2⟩ := corners_of D hin
  have e0 := D.e0; have ed := D.ed; have d12 := D.d12
  have hK : (T.K : ℝ) < 2 * ((T.K / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : T.K < 2 * (T.K / 2 + 1))
  have hK' : (T.K : ℝ) + 1 ≤ 2 * ((T.K / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : T.K + 1 ≤ 2 * (T.K / 2 + 1))
  obtain ⟨C, p, c1, c2, c3, c4, v, w, -, -, -, hsq⟩ := chart_of (T.K / 2 + 1) (T.K / 2 + 1) D b1 b2 (by linarith) (by linarith)
  rw [← hsq]
  exact search_sound (P := fun p => 144 * T.sc * 4194304 ^ 2 ≤ T.mass (C.sq p)) (fun B c p e hf hB hC => bound_sound h e hf hB hC)
    (fun B p hs => absurd hs Bool.false_ne_true) n (startBox C) (checkCell_sound (hc _ _ (by omega) (by omega)) c3 c4) p w v

/-- every square of side 12 cells in the container with slope in `[-1,1]`, not zero -/
theorem unit_square {T : Tab} (hy : TabSym T) (hq : Quarter T) {c : ℝ × ℝ} {σ : ℝ} (s0 : σ ≠ 0) (s1 : -1 ≤ σ) (s2 : σ ≤ 1) (hin : std c σ ⊆ cont T.K) : 144 * T.sc * 4194304 ^ 2 ≤ T.mass (std c σ) := by
  have hN : ((T.s : ℕ) : ℝ) * 4194304 = (12 * T.K + 48) * 4194304 := by rw [hy.s]; push_cast; ring
  -- one step for each symmetry
  have R : ∀ (c : ℝ × ℝ) (σ : ℝ), std c σ ⊆ cont T.K → std ((12 * T.K + 48) * 4194304 - c.1, c.2) (-σ) ⊆ cont T.K ∧
      T.mass (std ((12 * T.K + 48) * 4194304 - c.1, c.2) (-σ)) = T.mass (std c σ) := by
    intro c σ hi
    rw [← refl_std]
    refine ⟨by rw [← refl_cont]; exact preimage_mono hi, ?_⟩
    rw [← hN]; exact mass_refl hy (measurable_std _ _)
  have S : ∀ (c : ℝ × ℝ) (σ : ℝ), std c σ ⊆ cont T.K → std (c.2, c.1) (-σ) ⊆ cont T.K ∧ T.mass (std (c.2, c.1) (-σ)) = T.mass (std c σ) := by
    intro c σ hi
    rw [← swap_std]
    exact ⟨by rw [← swap_cont]; exact preimage_mono hi, mass_swap hy _⟩
  -- both coordinates of the centre in the lower half
  have key : ∀ (c : ℝ × ℝ) (σ : ℝ), σ ≠ 0 → -1 ≤ σ → σ ≤ 1 → std c σ ⊆ cont T.K → c.1 ≤ (24 + 6 * T.K) * 4194304 → c.2 ≤ (24 + 6 * T.K) * 4194304 →
      144 * T.sc * 4194304 ^ 2 ≤ T.mass (std c σ) := by
    intro c σ s0 s1 s2 hi h1 h2
    rcases lt_or_gt_of_ne s0 with hs | hs
    · obtain ⟨i1, i2⟩ := S c σ hi
      rw [← i2]
      exact hq _ _ (by linarith) (by linarith) i1 h2 h1
    · exact hq _ _ hs s2 hi h1 h2
  have key1 : ∀ (c : ℝ × ℝ) (σ : ℝ), σ ≠ 0 → -1 ≤ σ → σ ≤ 1 → std c σ ⊆ cont T.K → c.2 ≤ (24 + 6 * T.K) * 4194304 →
      144 * T.sc * 4194304 ^ 2 ≤ T.mass (std c σ) := by
    intro c σ s0 s1 s2 hi h2
    rcases le_total c.1 ((24 + 6 * T.K) * 4194304) with h1 | h1
    · exact key c σ s0 s1 s2 hi h1 h2
    · obtain ⟨i1, i2⟩ := R c σ hi
      rw [← i2]
      exact key _ _ (neg_ne_zero.2 s0) (by linarith) (by linarith) i1 (by simp only; linarith) h2
  rcases le_total c.2 ((24 + 6 * T.K) * 4194304) with h2 | h2
  · exact key1 c σ s0 s1 s2 hin h2
  · obtain ⟨i1, i2⟩ := S c σ hin
    obtain ⟨i3, i4⟩ := R _ _ i1
    obtain ⟨i5, i6⟩ := S _ _ i3
    rw [← i2, ← i4, ← i6]
    refine key1 _ _ ?_ ?_ ?_ i5 (by simp only; linarith)
    · simpa using s0
    · simp only [neg_neg]; linarith
    · simp only [neg_neg]; linarith
end SqCover
