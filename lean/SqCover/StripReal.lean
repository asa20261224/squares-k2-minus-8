import SqCover.Period
/-! The inequalities between real numbers behind the lemma on almost upright squares. All lengths are measured in cells. -/
namespace SqCover

/-- a piecewise linear function around a grid point -/
theorem Stp_neg {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x r : ℝ} (hx : x = 4194304 * ((k + 1 : ℕ) + r)) (h0 : -1 ≤ r) (h1 : r ≤ 0) :
    Stp n a x = 4194304 * (∑ l ∈ Finset.range (k + 1), a l + a k * r) := by
  push_cast at hx
  rw [Stp_in a hk (by linarith) (by linarith), Finset.sum_range_succ, hx]; ring
theorem Stp_pos {n : ℕ} (a : ℕ → ℝ) {k : ℕ} (hk : k < n) {x r : ℝ} (hx : x = 4194304 * (k + r)) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Stp n a x = 4194304 * (∑ l ∈ Finset.range k, a l + a k * r) := by
  rw [Stp_in a hk (by linarith) (by linarith), hx]; ring

/-- upper bound around a grid point where the slope decreases -/
theorem Stp_up {n : ℕ} {a : ℕ → ℝ} {k : ℕ} (hk : k + 1 < n) (ha : a (k + 1) ≤ a k) {x r : ℝ} (hx : x = 4194304 * ((k + 1 : ℕ) + r)) (h0 : -1 ≤ r) (h1 : r ≤ 1) :
    Stp n a x ≤ 4194304 * (∑ l ∈ Finset.range (k + 1), a l + a (k + 1) * r) := by
  rcases le_total r 0 with h | h
  · rw [Stp_neg a (by omega) hx h0 h]
    have := mul_nonneg (sub_nonneg.2 ha) (neg_nonneg.2 h)
    nlinarith
  · rw [Stp_pos a hk hx h h1]
/-- lower bound; `w` is a smaller argument, `m` its negative part -/
theorem Stp_lo {n : ℕ} {a : ℕ → ℝ} {k : ℕ} (hk : k + 1 < n) (ha : a (k + 1) ≤ a k) {x r w m : ℝ} (hx : x = 4194304 * ((k + 1 : ℕ) + r)) (h0 : -1 ≤ r) (h1 : r ≤ 1)
    (hw : w ≤ r) (m0 : 0 ≤ m) (m1 : -w ≤ m) :
    4194304 * (∑ l ∈ Finset.range (k + 1), a l + a (k + 1) * r - (a k - a (k + 1)) * m) ≤ Stp n a x := by
  have hd := sub_nonneg.2 ha
  rcases le_total r 0 with h | h
  · rw [Stp_neg a (by omega) hx h0 h]
    have := mul_nonneg hd (by linarith : 0 ≤ m + r)
    nlinarith
  · rw [Stp_pos a hk hx h h1]
    have := mul_nonneg hd m0
    nlinarith

/-- the terms of first order in the height of the lowest corner -/
theorem height_terms {p p' q δ η w m τ l : ℝ} (hp : p ≤ p') (hq : p' ≤ q) (p0 : 0 ≤ p) (η0 : 0 ≤ η) (t0 : 0 < τ) (hw : w = δ - η) (hl : 0 ≤ l)
    (hm : (0 ≤ w ∧ m = 0) ∨ (w ≤ 0 ∧ m = -w)) (hδ : 0 ≤ δ ∨ δ = -(τ * l)) : -(q * η) - q * (τ * l) ≤ -(p * δ) + p' * w - (q - p') * m := by
  have q0 : 0 ≤ q := by linarith
  have hτl := mul_nonneg t0.le hl
  rcases hm with ⟨w0, rfl⟩ | ⟨w0, rfl⟩
  · have d0 : 0 ≤ δ := by linarith
    rw [hw]
    nlinarith [mul_nonneg (sub_nonneg.2 hp) d0, mul_nonneg (sub_nonneg.2 hq) η0, mul_nonneg q0 hτl]
  · rw [hw]
    rcases hδ with d0 | d0
    · nlinarith [mul_nonneg (by linarith : 0 ≤ q - p) d0, mul_nonneg q0 hτl]
    · rw [d0]; nlinarith [mul_nonneg p0 hτl]

/-- the piecewise linear function with slopes `s0`, `s1` -/
noncomputable def kink (s0 s1 r : ℝ) : ℝ := if r ≤ 0 then s0 * r else s1 * r

theorem kink_neg {s0 s1 r : ℝ} (h : r ≤ 0) : kink s0 s1 r = s0 * r := by unfold kink; exact ite_eq_left_of_eq_true _ _ (eq_true h)
theorem kink_pos {s0 s1 r : ℝ} (h : 0 ≤ r) : kink s0 s1 r = s1 * r := by
  rcases h.lt_or_eq with h | h
  · unfold kink; exact ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 h))
  · rw [← h, kink_neg le_rfl]; ring

/-- the line near the top edge loses a piece, the line near the bottom edge gains one -/
theorem loss_bound {s0 s1 r h e l τ η : ℝ} (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (r0 : r ≤ 0) (hh6 : h ≤ 6 * τ) (he : e ≤ 12 * τ)
    (heh : 6 * τ - τ * η ≤ e - h) (hl : 0 ≤ l) (heh0 : 0 ≤ e - h) :
    (r + e + l ≤ 0 → kink s0 s1 (r + h + l) - kink s0 s1 r - (kink s0 s1 (r + e + l) - kink s0 s1 (r + e)) ≤ 6 * τ * s0) ∧
    (kink s0 s1 (r + h + l) - kink s0 s1 r - (kink s0 s1 (r + e + l) - kink s0 s1 (r + e)) ≤ 6 * τ * s0 ∨
     kink s0 s1 (r + h + l) - kink s0 s1 r - (kink s0 s1 (r + e + l) - kink s0 s1 (r + e)) ≤ 6 * τ * s1 ∨
     kink s0 s1 (r + h + l) - kink s0 s1 r - (kink s0 s1 (r + e + l) - kink s0 s1 (r + e)) ≤ τ * (12 * s0 - 6 * s1) + τ * η * s1) := by
  have a1 := mul_le_mul_of_nonneg_right hh6 h0
  have a2 := mul_le_mul_of_nonneg_right hh6 h1
  have a3 := mul_le_mul_of_nonneg_right he h0
  have a4 := mul_le_mul_of_nonneg_right heh h1
  rw [kink_neg r0]
  constructor
  · intro hr
    rw [kink_neg (by linarith : r + h + l ≤ 0), kink_neg hr, kink_neg (by linarith : r + e ≤ 0)]
    linarith
  · rcases le_total (r + e + l) 0 with c3 | c3
    · left
      rw [kink_neg (by linarith : r + h + l ≤ 0), kink_neg c3, kink_neg (by linarith : r + e ≤ 0)]
      linarith
    · rw [kink_pos c3]
      rcases le_total (r + h + l) 0 with c1 | c1 <;> rcases le_total (r + e) 0 with c2 | c2
      · rw [kink_neg c1, kink_neg c2]
        rcases le_total s0 s1 with hs | hs
        · left; linarith [mul_nonneg (sub_nonneg.2 hs) c3]
        · right; right; linarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : 0 ≤ -(r + h + l))]
      · rw [kink_neg c1, kink_pos c2]
        rcases le_total s0 s1 with hs | hs
        · left; linarith [mul_nonneg (sub_nonneg.2 hs) hl]
        · right; right; linarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : 0 ≤ e - h - l)]
      · rw [kink_pos c1, kink_neg c2]
        right; right; linarith
      · rw [kink_pos c1, kink_pos c2]
        rcases le_total s0 s1 with hs | hs
        · right; left; linarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 r0)]
        · right; right; linarith [mul_nonneg (sub_nonneg.2 hs) c2]

/-- the final comparison: `A0`, `A1` are the values of the linear part at the two neighbouring grid points -/
theorem strip_final {τ η e ξ l κ σ q bh bh' sh s0 s1 Tj T' A0 A1 G : ℝ} (t0 : 0 < τ) (t1 : 1100 * τ ≤ 1) (η0 : 0 ≤ η) (η1 : η ≤ 6 * τ ^ 2) (e0 : 0 ≤ e) (he : e ≤ 12 * τ)
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1) (hl : 0 ≤ l) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1) (hsh0 : s0 ≤ sh) (hsh1 : s1 ≤ sh) (hq : 0 ≤ q) (hb : 0 ≤ bh) (hb' : 0 ≤ bh') (hT : 0 ≤ Tj) (hT' : 0 ≤ T')
    (c0 : κ + 6 * s0 ≤ A0) (c1 : κ + 6 * s0 ≤ A1) (c2 : κ + 6 * s1 ≤ A1) (c3 : κ + 12 * s0 - 6 * s1 ≤ A1)
    (S1 : 6 * q + 144 * bh + 144 * Tj + 73 * sh + bh' + T' ≤ 1100 * κ) (S2 : q + 6 * sh ≤ 1100 * σ)
    (G0 : ξ - 1 + e + l ≤ 0 → G ≤ 6 * τ * s0) (G1 : G ≤ 6 * τ * s0 ∨ G ≤ 6 * τ * s1 ∨ G ≤ τ * (12 * s0 - 6 * s1) + τ * η * s1) :
    0 ≤ -(q * η) - q * (τ * l) + τ * ((1 - ξ) * A0 + ξ * A1) - τ * (12 * bh * e + 12 * η * bh' + 12 * e * Tj + 11 * η * T') - G + σ * l := by
  have hsh : 0 ≤ sh := hs0.trans hsh0
  have ξ' : 0 ≤ 1 - ξ := by linarith
  have hτ2 : 0 ≤ τ ^ 2 := by positivity
  have hτη : 0 ≤ τ * η := by positivity
  -- the linear part against the loss
  have key : τ * κ - τ * (e + l) * (6 * sh) - τ * η * sh ≤ τ * ((1 - ξ) * A0 + ξ * A1) - G := by
    have b0 : (1 - ξ) * (κ + 6 * s0) ≤ (1 - ξ) * A0 := mul_le_mul_of_nonneg_left c0 ξ'
    have hel : 0 ≤ τ * (e + l) * (6 * sh) := by positivity
    have hhs : 0 ≤ τ * η * sh := by positivity
    -- one of the three alternatives `m`
    have alt : ∀ m : ℝ, κ + m ≤ A1 → m - 6 * s0 ≤ 6 * sh → 1 - ξ ≤ e + l → G ≤ τ * m + τ * η * sh → τ * κ - τ * (e + l) * (6 * sh) - τ * η * sh ≤ τ * ((1 - ξ) * A0 + ξ * A1) - G := by
      intro m m1 m2 m3 m4
      have b1 : ξ * (κ + m) ≤ ξ * A1 := mul_le_mul_of_nonneg_left m1 ξ0
      have b2 : (1 - ξ) * (m - 6 * s0) ≤ (e + l) * (6 * sh) :=
        (mul_le_mul_of_nonneg_left m2 ξ').trans (mul_le_mul_of_nonneg_right m3 (by positivity))
      have b3 : κ + m - (e + l) * (6 * sh) ≤ (1 - ξ) * A0 + ξ * A1 := by linarith
      have := mul_le_mul_of_nonneg_left b3 t0.le
      linarith
    rcases le_total (ξ - 1 + e + l) 0 with h | h
    · have g := G0 h
      have b1 : ξ * (κ + 6 * s0) ≤ ξ * A1 := mul_le_mul_of_nonneg_left c1 ξ0
      have b3 : κ + 6 * s0 ≤ (1 - ξ) * A0 + ξ * A1 := by linarith
      have := mul_le_mul_of_nonneg_left b3 t0.le
      linarith
    · rcases G1 with g | g | g
      · exact alt (6 * s0) c1 (by linarith) (by linarith) (by linarith)
      · exact alt (6 * s1) c2 (by linarith) (by linarith) (by linarith)
      · refine alt (12 * s0 - 6 * s1) (by linarith) (by linarith) (by linarith) ?_
        have := mul_le_mul_of_nonneg_left hsh1 hτη
        linarith
  -- the terms of second order
  have f1 : q * η ≤ q * (6 * τ ^ 2) := mul_le_mul_of_nonneg_left η1 hq
  have f2 : τ * e * (6 * sh) ≤ τ * (12 * τ) * (6 * sh) := by gcongr
  have f3 : τ * (bh * e) ≤ τ * (bh * (12 * τ)) := by gcongr
  have f4 : τ * (e * Tj) ≤ τ * (12 * τ * Tj) := by gcongr
  have f5 : τ * (η * bh') ≤ τ * (6 * τ ^ 2 * bh') := by gcongr
  have f6 : τ * (η * T') ≤ τ * (6 * τ ^ 2 * T') := by gcongr
  have f7 : τ * η * sh ≤ τ * (6 * τ ^ 2) * sh := by gcongr
  have g5 : τ * (6 * τ ^ 2 * bh') * 12 ≤ τ ^ 2 * bh' := by linarith [mul_nonneg (mul_nonneg hτ2 hb') (by linarith : 0 ≤ 1 - 72 * τ)]
  have g6 : τ * (6 * τ ^ 2 * T') * 11 ≤ τ ^ 2 * T' := by linarith [mul_nonneg (mul_nonneg hτ2 hT') (by linarith : 0 ≤ 1 - 66 * τ)]
  have g7 : τ * (6 * τ ^ 2) * sh ≤ τ ^ 2 * sh := by linarith [mul_nonneg (mul_nonneg hτ2 hsh) (by linarith : 0 ≤ 1 - 6 * τ)]
  have hκ : 0 ≤ κ := by linarith
  have k1 : τ ^ 2 * (6 * q + 144 * bh + 144 * Tj + 73 * sh + bh' + T') ≤ τ * κ := by
    have := mul_le_mul_of_nonneg_left S1 hτ2
    linarith [mul_nonneg (mul_nonneg t0.le hκ) (by linarith : 0 ≤ 1 - 1100 * τ)]
  have hσ : 0 ≤ σ := by linarith
  have k2 : τ * l * (q + 6 * sh) ≤ σ * l := by
    have := mul_le_mul_of_nonneg_left S2 (mul_nonneg t0.le hl)
    linarith [mul_nonneg (mul_nonneg hl hσ) (by linarith : 0 ≤ 1 - 1100 * τ)]
  linarith
end SqCover
