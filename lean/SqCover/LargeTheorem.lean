import SqCover.Reduce
import SqCover.Total
import SqCover.PerSound
/-! The main theorem for all `K ≥ 26`: finitely many tests of the pattern for `K = 27` are enough. -/
namespace SqCover

/-- If all tests of the pattern succeed, then for every `K ≥ 26` the smallest square into which `K² - 8` unit squares can be packed has side `K`. -/
theorem isLeast_large {T : Tab} {m : ℕ} (h1 : tabOK T = true) (h2 : linOK T = true) (h3 : perOK T = true) (h4 : midOK T = true) (h5 : totOK T = true)
    (h6 : ∀ j < 12, rowOK T j = true) (h7 : ∀ J < 14, checkRow T ruleP m J = true) {K : ℕ} (hK : 26 ≤ K) : IsLeast {L : ℝ | Packs (K ^ 2 - 8) L} K := by
  obtain ⟨h, hy⟩ := tabOK_sound h1 h2
  have P := perOK_sound h3
  have M := midOK_sound h4
  have W : Wall T := wall_of_tests h P (fun j hj => rowOK_sound (h6 j (by omega))) (n := m) (fun J hJ J' hJ' => by
    have := h7 J hJ
    simp only [checkRow, List.all_eq_true, List.mem_range, P.K] at this
    exact this J' (by omega))
  refine ⟨packs_grid (Nat.sub_le _ _), fun L hL => ?_⟩
  exact packing_bound (T := tabK T K) (tabK_sym hy P.K K) (quarterK hy P.K M W hK) (totalK hy P.K M h5 hK) hL
end SqCover
