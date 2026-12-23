import SqCover.Theorem
import SqCheck.Data25
import SqCover.K25.Row0
import SqCover.K25.Row1
import SqCover.K25.Row2
import SqCover.K25.Row3
import SqCover.K25.Row4
import SqCover.K25.Row5
import SqCover.K25.Row6
import SqCover.K25.Row7
import SqCover.K25.Row8
import SqCover.K25.Row9
import SqCover.K25.Row10
import SqCover.K25.Row11
import SqCover.K25.Row12

/-! `s(617) = s(25² - 8) = 25` -/
namespace SqCover

theorem K25 : T25.K = 25 := by native_decide
theorem tab25 : tabOK T25 = true := by native_decide
theorem lin25 : linOK T25 = true := by native_decide
theorem mass25 : massOK T25 617 = true := by native_decide

theorem rows25 : ∀ J < T25.K / 2 + 1, checkRow T25 noSkip 200 J = true := by
  rw [K25]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row25_0
  | 1, _ => exact row25_1
  | 2, _ => exact row25_2
  | 3, _ => exact row25_3
  | 4, _ => exact row25_4
  | 5, _ => exact row25_5
  | 6, _ => exact row25_6
  | 7, _ => exact row25_7
  | 8, _ => exact row25_8
  | 9, _ => exact row25_9
  | 10, _ => exact row25_10
  | 11, _ => exact row25_11
  | 12, _ => exact row25_12
  | J + 13, h => exact absurd h (by omega)

/-- The smallest square into which 617 = 25² - 8 unit squares can be packed has side 25. -/
theorem s_617 : IsLeast {L : ℝ | Packs 617 L} 25 := by
  have h := isLeast_of_tests (T := T25) (n := 617) (by rw [K25]; norm_num) tab25 lin25 mass25 rows25
  rwa [K25] at h
end SqCover
