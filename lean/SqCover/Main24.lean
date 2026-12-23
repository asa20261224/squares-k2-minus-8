import SqCover.Theorem
import SqCheck.Data24
import SqCover.K24.Row0
import SqCover.K24.Row1
import SqCover.K24.Row2
import SqCover.K24.Row3
import SqCover.K24.Row4
import SqCover.K24.Row5
import SqCover.K24.Row6
import SqCover.K24.Row7
import SqCover.K24.Row8
import SqCover.K24.Row9
import SqCover.K24.Row10
import SqCover.K24.Row11
import SqCover.K24.Row12

/-! `s(568) = s(24² - 8) = 24` -/
namespace SqCover

theorem K24 : T24.K = 24 := by native_decide
theorem tab24 : tabOK T24 = true := by native_decide
theorem lin24 : linOK T24 = true := by native_decide
theorem mass24 : massOK T24 568 = true := by native_decide

theorem rows24 : ∀ J < T24.K / 2 + 1, checkRow T24 noSkip 200 J = true := by
  rw [K24]
  intro J hJ
  match J, hJ with
  | 0, _ => exact row24_0
  | 1, _ => exact row24_1
  | 2, _ => exact row24_2
  | 3, _ => exact row24_3
  | 4, _ => exact row24_4
  | 5, _ => exact row24_5
  | 6, _ => exact row24_6
  | 7, _ => exact row24_7
  | 8, _ => exact row24_8
  | 9, _ => exact row24_9
  | 10, _ => exact row24_10
  | 11, _ => exact row24_11
  | 12, _ => exact row24_12
  | J + 13, h => exact absurd h (by omega)

/-- The smallest square into which 568 = 24² - 8 unit squares can be packed has side 24. -/
theorem s_568 : IsLeast {L : ℝ | Packs 568 L} 24 := by
  have h := isLeast_of_tests (T := T24) (n := 568) (by rw [K24]; norm_num) tab24 lin24 mass24 rows24
  rwa [K24] at h
end SqCover
