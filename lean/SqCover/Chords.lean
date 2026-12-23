import SqCover.AddLine
/-! The chords that a chart assigns to the lines lie in the square. -/
namespace SqCover
open Real

/-- the closed square with left edge on `x + s y = α`, bottom edge on `y - s x = β` and chord length `ℓ` -/
def sq (α β s ℓ : ℝ) : Set (ℝ × ℝ) := {q | α ≤ q.1 + s * q.2 ∧ q.1 + s * q.2 ≤ α + ℓ ∧ β ≤ q.2 - s * q.1 ∧ q.2 - s * q.1 ≤ β + ℓ}

/-- the square of a position in a chart -/
noncomputable def Chart.sq (C : Chart) (p : Pos) : Set (ℝ × ℝ) := SqCover.sq (C.α p) (C.β p) p.s (ell p.s)

variable {C : Chart} {p : Pos}

theorem Chart.Valid.s0 (h : C.Valid p) : 0 ≤ p.s := by unfold Pos.s; have := h.t0; positivity
theorem Chart.Valid.s1 (h : C.Valid p) : p.s ≤ 1 := by unfold Pos.s; have := h.t1; linarith

theorem X_succ (C : Chart) : ((ci (C.J + 1) * U : ℕ) : ℝ) = C.X + 12 * 4194304 := by unfold Chart.X ci; push_cast; ring
theorem Y_succ (C : Chart) : ((ci (C.J' + 1) * U : ℕ) : ℝ) = C.Y + 12 * 4194304 := by unfold Chart.Y ci; push_cast; ring

theorem chord_x1 (h : C.Valid p) (ht : C.tx = true) {y : ℝ} (h0 : p.a ≤ y) (h1 : y ≤ C.β p + p.s * C.X + ell p.s) : (C.X, y) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.x1 ht; have hl := ell_pos p.s
  have ha : C.α p = C.X + p.s * p.a := by unfold Chart.α; simp [ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> try rw [ha]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h0)]
  · nlinarith [mul_nonneg hs (by linarith : 0 ≤ ell p.s - (y - p.a)), mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ ell p.s)]
  · linarith
  · linarith

theorem chord_x2 (h : C.Valid p) (ht : C.tx = true) {y : ℝ} (h0 : C.β p + p.s * (C.X + 12 * 4194304) ≤ y) (h1 : y ≤ p.a + ust p.s) :
    (C.X + 12 * 4194304, y) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.x2 ht; have hl := ell_pos p.s; have hu := ell_eq p.s
  have ha : C.α p = C.X + p.s * p.a := by unfold Chart.α; simp [ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> try rw [ha]
  · nlinarith [mul_nonneg hs (by linarith : 0 ≤ y - (p.a + ust p.s - ell p.s)), mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ ell p.s)]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h1)]
  · linarith
  · linarith

theorem chord_x3 (h : C.Valid p) (ht : C.tx = false) {y : ℝ} (h0 : C.β p + p.s * C.X ≤ y) (h1 : y ≤ C.β p + p.s * C.X + ell p.s) : (C.X, y) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.x3 ht; have hx' := h.x4 ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h0)]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h1)]
  · linarith
  · linarith

theorem chord_y1 (h : C.Valid p) (ht : C.ty = true) {x : ℝ} (h0 : C.α p - p.s * C.Y ≤ x) (h1 : x ≤ p.b) : (x, C.Y) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.y1 ht; have hl := ell_pos p.s
  have ha : C.β p = C.Y - p.s * p.b := by unfold Chart.β; simp [ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> try rw [ha]
  · linarith
  · linarith
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg hs (by linarith : 0 ≤ ell p.s - (p.b - x)), mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ ell p.s)]

theorem chord_y2 (h : C.Valid p) (ht : C.ty = true) {x : ℝ} (h0 : p.b - ust p.s ≤ x) (h1 : x ≤ C.α p + ell p.s - p.s * (C.Y + 12 * 4194304)) :
    (x, C.Y + 12 * 4194304) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.y2 ht; have hl := ell_pos p.s; have hu := ell_eq p.s
  have ha : C.β p = C.Y - p.s * p.b := by unfold Chart.β; simp [ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> try rw [ha]
  · linarith
  · linarith
  · nlinarith [mul_nonneg hs (by linarith : 0 ≤ ell p.s - (x - (p.b - ust p.s))), mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ ell p.s)]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h0)]

theorem chord_y3 (h : C.Valid p) (ht : C.ty = false) {x : ℝ} (h0 : C.α p - p.s * C.Y ≤ x) (h1 : x ≤ C.α p + ell p.s - p.s * C.Y) : (x, C.Y) ∈ C.sq p := by
  have hs := h.s0; have hs1 := h.s1; have hx := h.y3 ht; have hx' := h.y4 ht
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only
  · linarith
  · linarith
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg hs (sub_nonneg.2 h0)]
end SqCover
