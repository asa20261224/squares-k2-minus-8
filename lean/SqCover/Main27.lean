import SqCover.LargeTheorem
import SqWall.Data27
import SqCover.K27.Row0
import SqCover.K27.Row1
import SqCover.K27.Row2
import SqCover.K27.Row3
import SqCover.K27.Row4
import SqCover.K27.Row5
import SqCover.K27.Row6
import SqCover.K27.Row7
import SqCover.K27.Row8
import SqCover.K27.Row9
import SqCover.K27.Row10
import SqCover.K27.Row11
import SqCover.K27.Row12
import SqCover.K27.Row13

/-! `s(k² - 8) = k` for all `k ≥ 26`. All computations take place in the table for `K = 27`. -/
namespace SqCover

theorem tab27 : tabOK T27 = true := by native_decide
theorem lin27 : linOK T27 = true := by native_decide
theorem per27 : perOK T27 = true := by native_decide
theorem mid27 : midOK T27 = true := by native_decide
theorem tot27 : totOK T27 = true := by native_decide
theorem near27 : ∀ j < 12, rowOK T27 j = true := by native_decide

theorem rows27 : ∀ J < 14, checkRow T27 ruleP 200 J = true := by
  intro J hJ
  match J, hJ with
  | 0, _ => exact row27_0
  | 1, _ => exact row27_1
  | 2, _ => exact row27_2
  | 3, _ => exact row27_3
  | 4, _ => exact row27_4
  | 5, _ => exact row27_5
  | 6, _ => exact row27_6
  | 7, _ => exact row27_7
  | 8, _ => exact row27_8
  | 9, _ => exact row27_9
  | 10, _ => exact row27_10
  | 11, _ => exact row27_11
  | 12, _ => exact row27_12
  | 13, _ => exact row27_13
  | J + 14, h => exact absurd h (by omega)

/-- For every `k ≥ 26` the smallest square into which `k² - 8` unit squares can be packed has side `k`. -/
theorem s_large {k : ℕ} (hk : 26 ≤ k) : IsLeast {L : ℝ | Packs (k ^ 2 - 8) L} k := isLeast_large tab27 lin27 per27 mid27 tot27 near27 rows27 hk
end SqCover
