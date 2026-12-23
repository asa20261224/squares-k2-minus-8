import SqCover.Edge
import SqCover.Lines
/-! Soundness of the recursion `edge`. -/
namespace SqCover
open MeasureTheory Set

variable {T : Tab}

/-- what the sums of an edge say about `∫ G(c + m y, y) dy`, without the error term -/
noncomputable def Acc.ev (a : Acc) (c m : ℝ) : ℝ := 4194304 * a.c + c * a.z - 4194304 * a.x + m / 2 * a.f

theorem aff_le {c d x x0 x1 M : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (e0 : c + d * x0 ≤ M) (e1 : c + d * x1 ≤ M) : c + d * x ≤ M := by
  have := min_le_aff (c := -c) (d := -d) h0 h1
  have h := (le_min (by linarith : -M ≤ -c + -d * x0) (by linarith : -M ≤ -c + -d * x1)).trans this
  linarith
theorem le_aff {c d x x0 x1 M : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (e0 : M ≤ c + d * x0) (e1 : M ≤ c + d * x1) : M ≤ c + d * x :=
  (le_min e0 e1).trans (min_le_aff h0 h1)

/-- the reference position as an affine function -/
theorem cast_ur {dec : Bool} {us W S w : ℕ} (hS : dec = true → S ≤ us) (hw : w ≤ W) :
    (ur dec us W S w : ℝ) = us * W + (if dec then -(S:ℝ) else S) * w := by
  unfold ur; cases dec
  · simp
  · have : S * w ≤ us * W := Nat.mul_le_mul (hS rfl) hw
    simp only [ite_true]; push_cast [Nat.cast_sub this]; ring

theorem piece_of_ok {dec : Bool} {vs us W S D i w₁ w₂ p₁ p₂ r₁ r₂ : ℕ} {c m : ℝ} (hW : 0 < W) (hvs : 0 < vs) (hD : D + 1 ≤ 4194304)
    (hS : dec = true → S ≤ us) (hr : (if dec then us else us + S) + 4 * 4194304 ≤ T.s * 4194304) (hv : vs + W < T.s * 4194304)
    (hd : ∀ w : ℝ, 0 ≤ w → w ≤ W → |(c + m * (vs + w)) * W - (us * W + (if dec then -(S:ℝ) else S) * w)| ≤ D * W)
    (h : pieceOK dec us W S D i w₁ w₂ p₁ p₂ r₁ r₂ = true) : w₁ ≤ w₂ ∧ w₂ ≤ W ∧ Piece T i (vs + w₁) (vs + w₂) (vs + p₁) (vs + p₂) (vs + r₁) (vs + r₂) c m (D + 1) := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, u1⟩, u2⟩, l1⟩, l2⟩, k1⟩, k2⟩, k3⟩, k4⟩ := h
  have w12 : w₁ ≤ w₂ := by omega
  have hWr : (0:ℝ) < W := by exact_mod_cast hW
  have hDr : (D:ℝ) + 1 ≤ 4194304 := by exact_mod_cast hD
  have hi2 : i + 1 < T.s := by
    have a1 : ur dec us W S w₁ ≤ (if dec then us else us + S) * W := by
      unfold ur; cases dec
      · simp only [Bool.false_eq_true, ite_false]; rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      · simp only [ite_true]; exact Nat.sub_le _ _
    have a2 : i * 4194304 * W ≤ ((if dec then us else us + S) + 1) * W := by rw [add_mul, one_mul]; exact l1.trans (Nat.add_le_add_right a1 _)
    have a3 := Nat.le_of_mul_le_mul_right a2 hW
    omega
  rw [← Nat.cast_le (α := ℝ)] at u1 u2 l1 l2
  push_cast [cast_ur hS (w12.trans h7), cast_ur hS h7] at u1 u2 l1 l2
  have loc : ∀ y : ℝ, y ∈ Ioo ((vs + w₁ : ℕ) : ℝ) (vs + w₂ : ℕ) → (0 ≤ y - vs ∧ y - vs ≤ W) ∧ ((w₁:ℝ) ≤ y - vs ∧ y - vs ≤ w₂) := by
    intro y hy
    have q1 := hy.1; have q2 := hy.2; push_cast at q1 q2
    have : (0:ℝ) ≤ w₁ := Nat.cast_nonneg _
    have : (w₂:ℝ) ≤ W := by exact_mod_cast h7
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have dist : ∀ y : ℝ, y ∈ Ioo ((vs + w₁ : ℕ) : ℝ) (vs + w₂ : ℕ) → |(c + m * y) * W - (us * W + (if dec then -(S:ℝ) else S) * (y - vs))| ≤ D * W := by
    intro y hy; have := hd _ (loc y hy).1.1 (loc y hy).1.2; rwa [show (vs:ℝ) + (y - vs) = y by ring] at this
  have hur : ∀ w : ℕ, w ≤ W → (ur dec us W S w : ℝ) = us * W + (if dec then -(S:ℝ) else S) * w := fun w hw => cast_ur hS hw
  generalize (if dec then -(S:ℝ) else S) = σ at *
  have low : ∀ a b : ℕ, w₁ ≤ a → b ≤ w₂ → clear dec false us W S D i a b = true → ∀ y ∈ Ioo ((vs + a : ℕ) : ℝ) (vs + b : ℕ), (i:ℝ) * 4194304 ≤ c + m * y := by
    intro a b ha hb hc y hy
    have q1 := hy.1; have q2 := hy.2; push_cast at q1 q2
    have ha' : (w₁:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b:ℝ) ≤ w₂ := by exact_mod_cast hb
    simp only [clear, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hc
    rcases hc with rfl | ⟨g1, g2⟩
    · linarith
    · rw [← Nat.cast_le (α := ℝ)] at g1 g2
      have hab : a < b := by exact_mod_cast (by linarith : (a:ℝ) < b)
      push_cast [hur a (by omega), hur b (by omega)] at g1 g2
      have := le_aff (x := y - vs) (x0 := a) (x1 := b) (by linarith) (by linarith) (by linarith : ((i:ℝ) * 4194304 + D) * W ≤ us * W + σ * a) (by linarith)
      have := (abs_le.1 (dist y ⟨by push_cast; linarith, by push_cast; linarith⟩)).1
      apply le_of_mul_le_mul_right _ hWr; linarith
  have upp : ∀ a b : ℕ, w₁ ≤ a → b ≤ w₂ → clear dec true us W S D i a b = true → ∀ y ∈ Ioo ((vs + a : ℕ) : ℝ) (vs + b : ℕ), c + m * y ≤ (i + 1) * 4194304 := by
    intro a b ha hb hc y hy
    have q1 := hy.1; have q2 := hy.2; push_cast at q1 q2
    have ha' : (w₁:ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b:ℝ) ≤ w₂ := by exact_mod_cast hb
    simp only [clear, Bool.or_eq_true, decide_eq_true_eq, ite_true, Bool.and_eq_true] at hc
    rcases hc with rfl | ⟨g1, g2⟩
    · linarith
    · rw [← Nat.cast_le (α := ℝ)] at g1 g2
      have hab : a < b := by exact_mod_cast (by linarith : (a:ℝ) < b)
      push_cast [hur a (by omega), hur b (by omega)] at g1 g2
      have := aff_le (x := y - vs) (x0 := a) (x1 := b) (by linarith) (by linarith) (by linarith : us * W + σ * a ≤ ((i:ℝ) + 1) * 4194304 * W - D * W) (by linarith)
      have := (abs_le.1 (dist y ⟨by push_cast; linarith, by push_cast; linarith⟩)).2
      apply le_of_mul_le_mul_right _ hWr; linarith
  refine ⟨w12, h7, ⟨i1, hi2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by positivity, by exact_mod_cast hD, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    have q := loc y hy
    have := le_aff q.2.1 q.2.2 (by linarith : (i:ℝ) * 4194304 * W - W ≤ us * W + σ * w₁) (by linarith)
    have := (abs_le.1 (dist y hy)).1
    apply le_of_mul_le_mul_right _ hWr; linarith
  · intro y hy
    have q := loc y hy
    have := aff_le q.2.1 q.2.2 (by linarith : us * W + σ * w₁ ≤ (((i:ℝ) + 1) * 4194304 + 1) * W) (by linarith)
    have := (abs_le.1 (dist y hy)).2
    apply le_of_mul_le_mul_right _ hWr; linarith
  · exact upp _ _ le_rfl (by omega) k1
  · exact upp _ _ (by omega) le_rfl k2
  · exact low _ _ le_rfl (by omega) k3
  · exact low _ _ (by omega) le_rfl k4

theorem edge_sound (h : TabOK T) {dec pos : Bool} {vs us W S D : ℕ} {c m : ℝ} (hW : 0 < W) (hvs : 0 < vs) (hD : D + 1 ≤ 4194304)
    (hS : dec = true → S ≤ us) (hr : (if dec then us else us + S) + 4 * 4194304 ≤ T.s * 4194304) (hv : vs + W < T.s * 4194304)
    (hd : ∀ w : ℝ, 0 ≤ w → w ≤ W → |(c + m * (vs + w)) * W - (us * W + (if dec then -(S:ℝ) else S) * w)| ≤ D * W) :
    ∀ (n i w₁ : ℕ) (a : Acc), edge T dec pos vs us W S D n i w₁ = some a →
      (pos = true → ∫ y in ((vs + w₁ : ℕ) : ℝ)..(vs + W : ℕ), GG T.s T.dens (c + m * y) y ≤ a.ev c m + a.e) ∧
      (pos = false → a.ev c m - a.e ≤ ∫ y in ((vs + w₁ : ℕ) : ℝ)..(vs + W : ℕ), GG T.s T.dens (c + m * y) y) := by
  have hu : Measurable (fun y : ℝ => c + m * y) := by fun_prop
  intro n
  induction n with
  | zero => intro i w₁ a e; exact absurd e (by simp [edge])
  | succ n ih =>
    intro i w₁ a e
    rw [edge] at e
    generalize cuts dec us W S D i w₁ = q at e
    obtain ⟨last, w₂, p₁, p₂, r₁, r₂⟩ := q
    simp only at e
    generalize (if dec then i - 1 else i + 1) = i' at e
    split_ifs at e with ok hw hl
    · obtain ⟨g1, g2, P⟩ := piece_of_ok hW hvs hD hS hr hv hd ok
      subst hw
      simp only [Option.some.injEq] at e; subst e
      constructor
      · intro hp; subst hp
        refine (piece_ub h P).trans (le_of_eq ?_)
        simp only [Acc.ev]; push_cast; ring
      · intro hp; subst hp
        refine le_trans (le_of_eq ?_) (piece_lb h P)
        simp only [Acc.ev]; push_cast; ring
    · obtain ⟨g1, g2, P⟩ := piece_of_ok hW hvs hD hS hr hv hd ok
      split at e
      · exact absurd e (by simp)
      · next a' e' =>
        simp only [Option.some.injEq] at e; subst e
        obtain ⟨i1, i2⟩ := ih _ _ _ e'
        have hadd := intervalIntegral.integral_add_adjacent_intervals (ii_GG (n := T.s) (g := T.dens) hu ((vs + w₁ : ℕ) : ℝ) ((vs + w₂ : ℕ) : ℝ)) (ii_GG hu _ ((vs + W : ℕ) : ℝ))
        constructor
        · intro hp
          subst hp
          have := piece_ub h P
          rw [← hadd]
          refine (add_le_add this (i1 rfl)).trans (le_of_eq ?_)
          simp only [Acc.ev]; push_cast; ring
        · intro hp
          subst hp
          have := piece_lb h P
          rw [← hadd]
          refine le_trans (le_of_eq ?_) (add_le_add this (i2 rfl))
          simp only [Acc.ev]; push_cast; ring
end SqCover
