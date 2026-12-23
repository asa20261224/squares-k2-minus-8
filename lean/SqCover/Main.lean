import SqCover.Main24
import SqCover.Main25
import SqCover.Main27

/-! # `s(k² - 8) = k` for every integer `k ≥ 24`

`Packs n L` (in `SqCover.Packing`) says that `n` unit squares, rotated in any way and with disjoint interiors, fit in the square `[0,L]²`. -/
namespace SqCover

/-- **Main theorem.** For every integer `k ≥ 24` the smallest square into which `k² - 8` unit squares can be packed has side `k`. -/
theorem main (k : ℕ) (hk : 24 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 8) L} k := by
  rcases Nat.lt_or_ge k 26 with h | h
  · have h' : k = 24 ∨ k = 25 := by omega
    rcases h' with rfl | rfl
    · exact_mod_cast s_568
    · exact_mod_cast s_617
  · exact s_large h

/-- a packing of `n` squares contains one of `m ≤ n` squares -/
theorem Packs.mono {m n : ℕ} (h : m ≤ n) {L : ℝ} : Packs n L → Packs m L := by
  rintro ⟨c, θ, h1, h2⟩
  exact ⟨fun i => c (Fin.castLE h i), fun i => θ (Fin.castLE h i), fun i => h1 _, fun i j hij => h2 _ _ (fun e => hij (Fin.castLE_injective h e))⟩

/-- the same for all `n` from `k² - 8` to `k²` -/
theorem main_range {k n : ℕ} (hk : 24 ≤ k) (h1 : k ^ 2 - 8 ≤ n) (h2 : n ≤ k ^ 2) : IsLeast {L : ℝ | Packs n L} k :=
  ⟨packs_grid h2, fun _ hL => (main k hk).2 (Packs.mono h1 hL)⟩

/-- `s(n)`: the infimum of the sides of the squares into which `n` unit squares can be packed -/
noncomputable def side (n : ℕ) : ℝ := sInf {L : ℝ | Packs n L}

theorem side_eq {k n : ℕ} (hk : 24 ≤ k) (h1 : k ^ 2 - 8 ≤ n) (h2 : n ≤ k ^ 2) : side n = k := (main_range hk h1 h2).csInf_eq
end SqCover
