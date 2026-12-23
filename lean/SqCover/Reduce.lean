import SqCover.Large
import SqCover.Centre
/-! Every unit square in a container of side `K ≥ 26` has measure at least 1. -/
namespace SqCover
open MeasureTheory Set

theorem cel_add {x : ℝ} (h : 0 < x) (n : ℕ) : cel (x + n * 4194304) = cel x + n := by
  have := cel_spec h
  exact cel_eq (by push_cast; linarith) (by push_cast; linarith)

/-- the cell of a point that is not on the grid -/
theorem adm_of {K m : ℕ} {x : ℝ} (hx : ∀ k : ℕ, x ≠ k * 4194304) (a : (24 + 12 * m) * 4194304 ≤ x + 12 * m * 4194304) (b : x + 12 * m * 4194304 ≤ (204 + 12 * m) * 4194304)
    (c : x + 12 * m * 4194304 ≤ (12 * K - 119) * 4194304) (d : m ≠ 0 → (168 + 12 * m) * 4194304 ≤ x + 12 * m * 4194304) :
    0 < x ∧ x ≤ 372 * 4194304 ∧ cel (x + 12 * m * 4194304) = cel x + 12 * m ∧ Adm K (cel x) (cel x + 12 * m) := by
  have h24 : 24 * 4194304 < x := lt_of_le_of_ne (by linarith) (by have := hx 24; push_cast at this; exact Ne.symm this)
  have h0 : 0 < x := by linarith
  have e : cel (x + 12 * m * 4194304) = cel x + 12 * m := by
    have := cel_add h0 (12 * m); push_cast at this; exact this
  have hc := cel_spec h0
  have c0 : 24 ≤ cel x := by have := lt_of_cells (i := 24) (k := cel x + 1) (by push_cast; linarith [hc.2]); omega
  have c1 : cel x < 204 := lt_of_cells (i := cel x) (k := 204) (by push_cast; linarith [hc.1])
  have c2 : cel x + 12 * m + 119 < 12 * K := by
    have : ((cel x + 12 * m + 119 : ℕ) : ℝ) < ((12 * K : ℕ) : ℝ) := by push_cast; linarith [hc.1]
    exact_mod_cast this
  have c3 : m ≠ 0 → 168 ≤ cel x := by
    intro hm
    have h168 : 168 * 4194304 < x := lt_of_le_of_ne (by linarith [d hm]) (by have := hx 168; push_cast at this; exact Ne.symm this)
    have := lt_of_cells (i := 168) (k := cel x + 1) (by push_cast; linarith [hc.2]); omega
  refine ⟨h0, by linarith, e, ?_⟩
  rcases Nat.lt_or_ge (cel x) 168 with h | h
  · have hm : m = 0 := by by_contra hm; have := c3 hm; omega
    subst hm
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact Or.inr ⟨h, c1, by omega, by omega, by omega⟩

variable {T : Tab}

/-- the pattern for 27, moved by whole unit squares, lies below the pattern for `K` -/
theorem transfer (hy : TabSym T) (hT : T.K = 27) (M : Mid T) {K : ℕ} (hK : 26 ≤ K) {Q : Set (ℝ × ℝ)} (mQ : MeasurableSet Q) {m m' : ℕ}
    (hx : ∀ q ∈ Q, ((24 + 12 * m) * 4194304 ≤ q.1 ∧ q.1 ≤ (204 + 12 * m) * 4194304) ∧ q.1 ≤ (12 * K - 119) * 4194304 ∧ (m ≠ 0 → (168 + 12 * m) * 4194304 ≤ q.1))
    (hx' : ∀ q ∈ Q, ((24 + 12 * m') * 4194304 ≤ q.2 ∧ q.2 ≤ (204 + 12 * m') * 4194304) ∧ q.2 ≤ (12 * K - 119) * 4194304 ∧ (m' ≠ 0 → (168 + 12 * m') * 4194304 ≤ q.2)) :
    T.mass (shf (12 * m * 4194304) (12 * m' * 4194304) ⁻¹' Q) ≤ (tabK T K).mass Q := by
  have hs : T.s = 372 := by rw [hy.s, hT]
  have hs' : ((T.s : ℕ) : ℝ) = 372 := by rw [hs]; norm_num
  have hS : (tabK T K).s = 12 * K + 48 := rfl
  have hS' : (((tabK T K).s : ℕ) : ℝ) = 12 * K + 48 := by rw [hS]; push_cast; ring
  have hKr : (26:ℝ) ≤ K := by exact_mod_cast hK
  -- a line
  have line : ∀ (I n n' : ℕ) (y : ℝ), I < T.K → (∀ k : ℕ, y ≠ k * 4194304) → ((24 + 12 * n) * 4194304 ≤ pos (I + n) ∧ pos (I + n) ≤ (204 + 12 * n) * 4194304) →
      pos (I + n) ≤ (12 * K - 119) * 4194304 → (n ≠ 0 → (168 + 12 * n) * 4194304 ≤ pos (I + n)) →
      ((24 + 12 * n') * 4194304 ≤ y + 12 * n' * 4194304 ∧ y + 12 * n' * 4194304 ≤ (204 + 12 * n') * 4194304) → y + 12 * n' * 4194304 ≤ (12 * K - 119) * 4194304 →
      (n' ≠ 0 → (168 + 12 * n') * 4194304 ≤ y + 12 * n' * 4194304) → T.lnd I y ≤ (tabK T K).lnd (I + n) (y + 12 * n' * 4194304) := by
    intro I n n' y hI hy0 h1 h2 h3 h4 h5 h6
    obtain ⟨a0, a1, a2, a3⟩ := adm_of (K := K) (m := n') hy0 h4.1 h4.2 h5 h6
    rw [pos_eq] at h1 h2 h3
    push_cast at h1 h2 h3
    have b1 : I < 16 := by have : (I:ℝ) < 16 := by linarith [h1.2]
                           exact_mod_cast this
    have b2 : I + n + 12 ≤ K := by
      have : ((I + n + 11 : ℕ) : ℝ) < K := by push_cast; linarith
      have : I + n + 11 < K := by exact_mod_cast this
      omega
    have b3 : n ≠ 0 → 12 ≤ I := fun h => by
      have : (12:ℝ) ≤ I := by linarith [h3 h]
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos (I + n) with h0 | h0
    · have : I = 0 := by omega
      subst this
      rw [lnd_zero hy]; exact lnd_nonneg _ _
    · have c1 : cel y < T.s := cel_lt a0 (by rw [hs']; exact a1)
      have c2 : 0 < y + 12 * n' * 4194304 := by have : (0:ℝ) ≤ 12 * n' * 4194304 := by positivity
                                                linarith
      have c3 : y + 12 * n' * 4194304 ≤ (tabK T K).s * 4194304 := by rw [hS']; linarith
      have e1 : T.lnd I y = at' T.ld T.s I (cel y) := by unfold Tab.lnd stp; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨a0, by rw [hs']; exact a1⟩)
      have e2 : (tabK T K).lnd (I + n) (y + 12 * n' * 4194304) = at' (tabK T K).ld (tabK T K).s (I + n) (cel y + 12 * n') := by
        unfold Tab.lnd stp; rw [← a2]; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨c2, c3⟩)
      have c4 : cel y + 12 * n' < (tabK T K).s := by rw [← a2]; exact cel_lt c2 c3
      rw [e1, e2, ld_tabK T K (by omega) c4, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      have := line_adm M hK a3 (I' := I) (I := I + n) (by
        by_cases hn : n = 0
        · by_cases h12 : I ≤ 12
          · left; omega
          · right; omega
        · have := b3 hn; right; omega)
      exact_mod_cast this
  refine mass_shift_le mQ m m' (fun x y h1 h2 h3 => ?_) (fun I hI y h2 h3 => ?_) (fun I hI h1 y h3 => ?_) (fun I hI x h2 h3 => ?_) (fun I hI h1 x h3 => ?_)
  · have k1 := hx _ h3; have k2 := hx' _ h3
    obtain ⟨a0, a1, a2, a3⟩ := adm_of (K := K) (m := m) h1 k1.1.1 k1.1.2 k1.2.1 k1.2.2
    obtain ⟨b0, b1, b2, b3⟩ := adm_of (K := K) (m := m') h2 k2.1.1 k2.1.2 k2.2.1 k2.2.2
    have c2 : 0 < x + 12 * m * 4194304 := by have : (0:ℝ) ≤ 12 * m * 4194304 := by positivity
                                             linarith
    have c3 : x + 12 * m * 4194304 ≤ (tabK T K).s * 4194304 := by rw [hS']; linarith [k1.2.1]
    have d2 : 0 < y + 12 * m' * 4194304 := by have : (0:ℝ) ≤ 12 * m' * 4194304 := by positivity
                                              linarith
    have d3 : y + 12 * m' * 4194304 ≤ (tabK T K).s * 4194304 := by rw [hS']; linarith [k2.2.1]
    have c4 : cel x + 12 * m < (tabK T K).s := by rw [← a2]; exact cel_lt c2 c3
    have d4 : cel y + 12 * m' < (tabK T K).s := by rw [← b2]; exact cel_lt d2 d3
    rw [gd_eq, gd_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨a0, by rw [hs']; exact a1⟩, b0, by rw [hs']; exact b1⟩), ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨c2, c3⟩, d2, d3⟩), a2, b2]
    unfold Tab.dens
    rw [g_tabK T K c4 d4]
    exact_mod_cast cell_adm hy hT M hK a3 b3
  · have k1 := hx _ h3; have k2 := hx' _ h3
    exact line I m m' y hI h2 k1.1 k1.2.1 k1.2.2 k2.1 k2.2.1 k2.2.2
  · have k1 := (hx _ h3).2.1
    simp only at k1
    rw [pos_eq] at k1
    have : (K:ℝ) ≤ ((I + m : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  · have k1 := hx _ h3; have k2 := hx' _ h3
    exact line I m' m x hI h2 k2.1 k2.2.1 k2.2.2 k1.1 k1.2.1 k1.2.2
  · have k1 := (hx' _ h3).2.1
    simp only at k1
    rw [pos_eq] at k1
    have : (K:ℝ) ≤ ((I + m' : ℕ) : ℝ) := by exact_mod_cast h1
    linarith

theorem std_bounds {c : ℝ × ℝ} {τ d : ℝ} (D : Dir τ d) {q : ℝ × ℝ} (h : q ∈ std c τ) :
    (c.1 - (d + τ * d) / 2 ≤ q.1 ∧ q.1 ≤ c.1 + (d + τ * d) / 2) ∧ (c.2 - (d + τ * d) / 2 ≤ q.2 ∧ q.2 ≤ c.2 + (d + τ * d) / 2) := by
  have t0 := D.t0; have hd := D.hd
  have hp : 0 < 1 + τ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := mem_std.1 h
  rw [abs_le, hd] at h1 h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ hp
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2.2)]
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h2.1)]
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1.1)]
  · nlinarith [mul_nonneg t0.le (sub_nonneg.2 h1.2)]

theorem shf_std (a b : ℝ) (c : ℝ × ℝ) (σ : ℝ) : shf a b ⁻¹' std c σ = std (c.1 - a, c.2 - b) σ := by
  ext q; rw [mem_preimage, mem_std, mem_std]; unfold shf; simp only
  rw [show q.1 + a - c.1 = q.1 - (c.1 - a) by ring, show q.2 + b - c.2 = q.2 - (c.2 - b) by ring]

/-- the squares along the bottom wall -/
theorem bottom (hy : TabSym T) (hT : T.K = 27) (M : Mid T) (W : Wall T) {K : ℕ} (hK : 26 ≤ K) {c : ℝ × ℝ} {τ d : ℝ} (D : Dir τ d)
    (x0 : 24 * 4194304 ≤ c.1 - (d + τ * d) / 2) (x1 : c.1 + (d + τ * d) / 2 ≤ (12 * K - 119) * 4194304)
    (y0 : 24 * 4194304 ≤ c.2 - (d + τ * d) / 2) (y1 : c.2 - (d + τ * d) / 2 < 167 * 4194304) :
    144 * T.sc * 4194304 ^ 2 ≤ (tabK T K).mass (std c τ) := by
  have d12 := D.d12; have e1 := D.e1; have e0 := D.e0
  have hKr : (26:ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨m, m0, m1, m2⟩ : ∃ m : ℕ, (24 + 12 * m) * 4194304 ≤ c.1 - (d + τ * d) / 2 ∧ c.1 - (d + τ * d) / 2 < (180 + 12 * m) * 4194304 ∧ (m ≠ 0 → (168 + 12 * m) * 4194304 ≤ c.1 - (d + τ * d) / 2) := by
    rcases lt_or_ge (c.1 - (d + τ * d) / 2) (180 * 4194304) with h | h
    · exact ⟨0, by push_cast; linarith, by push_cast; linarith, fun h => absurd rfl h⟩
    · obtain ⟨J, j0, j1⟩ := exists_cell (x := c.1 - (d + τ * d) / 2 - 144 * 4194304) (by linarith)
      exact ⟨J, by linarith, by linarith, fun _ => by linarith⟩
  have tr := transfer hy hT M hK (measurable_std c τ) (m := m) (m' := 0) (fun q hq => by
      have b := (std_bounds D hq).1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, fun h => by linarith [m2 h]⟩) (fun q hq => by
      have b := (std_bounds D hq).2
      push_cast
      exact ⟨⟨by linarith, by linarith⟩, by linarith, fun h => absurd rfl h⟩)
  rw [shf_std] at tr
  refine le_trans (W _ τ d D ?_ ?_ ?_ ?_) tr <;> simp only <;> push_cast <;> linarith

theorem phi_mid {K i : ℕ} (h0 : 167 ≤ i) (h1 : i + 120 ≤ 12 * K) (_ : 26 ≤ K) : 167 ≤ phi K i := by
  unfold phi
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  split_ifs <;> omega

/-- the squares in the centre -/
theorem centreK (M : Mid T) {K : ℕ} (hK : 26 ≤ K) {c : ℝ × ℝ} {τ d : ℝ} (D : Dir τ d)
    (x0 : 167 * 4194304 ≤ c.1 - (d + τ * d) / 2) (x1 : c.1 + (d + τ * d) / 2 ≤ (12 * K - 119) * 4194304)
    (y0 : 167 * 4194304 ≤ c.2 - (d + τ * d) / 2) (y1 : c.2 + (d + τ * d) / 2 ≤ (12 * K - 119) * 4194304) :
    144 * T.sc * 4194304 ^ 2 ≤ (tabK T K).mass (std c τ) := by
  have hS' : (((tabK T K).s : ℕ) : ℝ) = 12 * K + 48 := by change (((12 * K + 48 : ℕ)) : ℝ) = _; push_cast; ring
  have hsq : std c τ = sq ((c.1 - (d - τ * d) / 2) + τ * (c.2 - (d + τ * d) / 2)) ((c.2 - (d + τ * d) / 2) - τ * (c.1 - (d - τ * d) / 2)) τ (ell τ) := by
    unfold std; rw [D.hd]; congr 1 <;> ring
  have cell : ∀ x : ℝ, 167 * 4194304 < x → x ≤ (12 * K - 119) * 4194304 → (0 < x ∧ x ≤ (tabK T K).s * 4194304) ∧ 167 ≤ phi K (cel x) := by
    intro x h1 h2
    have h0 : 0 < x := by linarith
    have hc := cel_spec h0
    refine ⟨⟨h0, by rw [hS']; linarith⟩, phi_mid ?_ ?_ hK⟩
    · have := lt_of_cells (i := 167) (k := cel x + 1) (by push_cast; linarith [hc.2]); omega
    · have : ((cel x + 119 : ℕ) : ℝ) < ((12 * K : ℕ) : ℝ) := by push_cast; linarith [hc.1]
      have : cel x + 119 < 12 * K := by exact_mod_cast this
      omega
  have key := centre_area (x2 := c.1 - (d - τ * d) / 2) (y2 := c.2 - (d + τ * d) / 2) D (n := (tabK T K).s) (g := (tabK T K).dens) (tabK T K).dens_nonneg (m := T.sc)
    (fun x y h1 h2 h3 => by
      rw [← hsq] at h3
      have b := std_bounds D h3
      simp only at b
      obtain ⟨c1, c2⟩ := cell x (by linarith) (by linarith [b.1.2])
      obtain ⟨c3, c4⟩ := cell y (by linarith) (by linarith [b.2.2])
      rw [gd_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨c1, c3⟩)]
      unfold Tab.dens
      rw [g_tabK T K (cel_lt c1.1 c1.2) (cel_lt c3.1 c3.2)]
      exact_mod_cast M.C _ c2 (phi_lt _ _) _ c4 (phi_lt _ _))
  rw [← hsq] at key
  have v := Finset.sum_nonneg (fun I (_ : I ∈ Finset.range (tabK T K).K) => vert_nonneg (T := tabK T K) (std c τ) I)
  have w := Finset.sum_nonneg (fun I (_ : I ∈ Finset.range (tabK T K).K) => hori_nonneg (T := tabK T K) (std c τ) I)
  unfold Tab.mass
  linarith

/-- all squares whose centre lies in the lower left quarter -/
theorem quarterK (hy : TabSym T) (hT : T.K = 27) (M : Mid T) (W : Wall T) {K : ℕ} (hK : 26 ≤ K) : Quarter (tabK T K) := by
  intro c τ t0 t1 hin h1 h2
  change c.1 ≤ (24 + 6 * (K:ℝ)) * 4194304 at h1
  change c.2 ≤ (24 + 6 * (K:ℝ)) * 4194304 at h2
  change 144 * (T.sc : ℝ) * 4194304 ^ 2 ≤ _
  obtain ⟨d, D⟩ := exists_dir t0 t1
  obtain ⟨b1, b2⟩ := corners_of D hin
  have d12 := D.d12; have e1 := D.e1; have e0 := D.e0
  have hKr : (26:ℝ) ≤ K := by exact_mod_cast hK
  rcases lt_or_ge (c.2 - (d + τ * d) / 2) (167 * 4194304) with hc | hc
  · exact bottom hy hT M W hK D b1 (by linarith) b2 hc
  · rcases lt_or_ge (c.1 - (d + τ * d) / 2) (167 * 4194304) with hc' | hc'
    · -- the squares along the left wall
      have hY := tabK_sym hy hT K
      have hN : (((tabK T K).s : ℕ) : ℝ) * 4194304 = (12 * K + 48) * 4194304 := by change (((12 * K + 48 : ℕ)) : ℝ) * _ = _; push_cast; ring
      have m1 := mass_swap hY (std c τ)
      have m2 := mass_refl hY (measurable_std (c.2, c.1) (-τ))
      rw [swap_std] at m1
      rw [refl_std, neg_neg, hN, m1] at m2
      rw [← m2]
      exact bottom hy hT M W hK D (by simp only; linarith) (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
    · exact centreK M hK D hc' (by linarith) hc (by linarith)
end SqCover
