import SqCover.Excl
/-! The search visits every square of the chart. -/
namespace SqCover

theorem splitAt_ge (B : Box) (w : Nat × Nat × Nat) : 2 ≤ splitAt B w := by
  unfold splitAt; split_ifs <;> decide

theorem step_cases (T : Tab) (R : Rule) (C : Chart) (B : Box) :
    (step T R C B = 0 → ∃ c, coef T C B (geo C B) = some c ∧ final C B (geo C B) c = true) ∧
    (step T R C B = 1 → exclX C B = true ∨ exclY C B = true ∨ R.skip C B (geo C B) = true) := by
  have hw := splitAt_ge B (R.weights T C B (geo C B) (coef T C B (geo C B)))
  unfold step
  dsimp only
  generalize splitAt B (R.weights T C B (geo C B) (coef T C B (geo C B))) = w at *
  generalize coef T C B (geo C B) = c
  by_cases h1 : accept C B (geo C B) c = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    cases c with
    | none => exact absurd h1 (by simp [accept])
    | some c => exact ⟨c, rfl, h1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : (exclX C B || exclY C B || R.skip C B (geo C B)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun h => absurd h (by decide), fun _ => by simpa [or_assoc] using h2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem search_succ (T : Tab) (R : Rule) (C : Chart) (n : ℕ) (B : Box) :
    search T R C (n + 1) B = branch (search T R C n) B (step T R C B) := by
  rfl

/-- if the bound proves `P` for every square of a box that passes the final test, and `P` holds for the boxes that are skipped,
then a successful search proves `P` -/
theorem search_sound {T : Tab} {R : Rule} {C : Chart} {P : Pos → Prop}
    (hP : ∀ (B : Box) (c : Coef) (p : Pos), coef T C B (geo C B) = some c → final C B (geo C B) c = true → B.Has p → C.Valid p → P p)
    (hS : ∀ (B : Box) (p : Pos), R.skip C B (geo C B) = true → B.Has p → C.Valid p → P p) :
    ∀ (n : ℕ) (B : Box), search T R C n B = true → ∀ p : Pos, B.Has p → C.Valid p → P p := by
  intro n
  induction n with
  | zero => intro B h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro B h p hB hC
    obtain ⟨s0, s1⟩ := step_cases T R C B
    rw [search_succ] at h
    generalize step T R C B = w at *
    generalize search T R C n = S at *
    match w with
    | 0 => obtain ⟨c, e1, e2⟩ := s0 rfl; exact hP B c p e1 e2 hB hC
    | 1 =>
      rcases s1 rfl with h | h | h
      · exact (exclX_sound h hB hC).elim
      · exact (exclY_sound h hB hC).elim
      · exact hS B p h hB hC
    | 2 =>
      simp only [branch, Bool.and_eq_true] at h
      rcases le_total p.a (((B.a0 + B.a1) / 2 : ℕ) : ℝ) with hm | hm
      · exact ih _ h.1 p ⟨hB.a0, hm, hB.b0, hB.b1, hB.t0, hB.t1⟩ hC
      · exact ih _ h.2 p ⟨hm, hB.a1, hB.b0, hB.b1, hB.t0, hB.t1⟩ hC
    | 3 =>
      simp only [branch, Bool.and_eq_true] at h
      rcases le_total p.b (((B.b0 + B.b1) / 2 : ℕ) : ℝ) with hm | hm
      · exact ih _ h.1 p ⟨hB.a0, hB.a1, hB.b0, hm, hB.t0, hB.t1⟩ hC
      · exact ih _ h.2 p ⟨hB.a0, hB.a1, hm, hB.b1, hB.t0, hB.t1⟩ hC
    | 4 =>
      simp only [branch, Bool.and_eq_true] at h
      rcases le_total p.t (((B.t0 + B.t1) / 2 : ℕ) : ℝ) with hm | hm
      · exact ih _ h.1 p ⟨hB.a0, hB.a1, hB.b0, hB.b1, hB.t0, hm⟩ hC
      · exact ih _ h.2 p ⟨hB.a0, hB.a1, hB.b0, hB.b1, hm, hB.t1⟩ hC
    | w + 5 => simp [branch] at h
end SqCover
