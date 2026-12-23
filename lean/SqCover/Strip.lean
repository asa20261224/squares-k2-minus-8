import SqCover.StripLines
import SqCover.StripReal
/-! Almost upright squares in the periodic part whose lowest corner lies near a line `y = 12 j` have measure at least 1. -/
namespace SqCover
open MeasureTheory Set

/-- contribution of the vertical lines at a grid point, to first order in the slope -/
noncomputable def vnode (Tj T' : ℝ) (u : ℕ) : ℝ := if u % 12 = 0 then -(12 * Tj) else (12 - ((u % 12 : ℕ) : ℝ)) * (T' - Tj)
/-- twice the linear part at a grid point -/
noncomputable def Tab.node (T : Tab) (j u : ℕ) : ℝ :=
  mu12 (T.pg (12 * j + 36)) u - mu12 (T.pg (12 * j + 24)) u + 2 * vnode (T.pv (12 * j + 24)) (T.pv (12 * j + 36)) u

/-- the finitely many conditions on the row `j` of the pattern -/
structure StripRow (T : Tab) (j : ℕ) (κ σ bh bh' sh : ℝ) : Prop where
  full : 144 * (T.sc : ℝ) ≤ ∑ k ∈ Finset.range 12, T.pr (12 * j + 24 + k) + ∑ k ∈ Finset.range 12, T.pv (12 * j + 24 + k) + ∑ m ∈ Finset.range 12, T.pl (j + 1) m
  p0 : T.pr (12 * j + 24) + T.pv (12 * j + 24) ≤ T.pr (12 * j + 36) + T.pv (12 * j + 36)
  b : ∀ i, T.pg (12 * j + 24) i ≤ bh
  b' : ∀ i, T.pg (12 * j + 36) i ≤ bh'
  s : ∀ i, T.pl (j + 1) i ≤ sh
  gain : j ≠ 0 → ∀ i, T.pl (j + 1) i + σ ≤ T.pl j i
  n0 : ∀ u, 2 * κ + 12 * T.pl (j + 1) u ≤ T.node j u
  n1 : ∀ u, 2 * κ + 12 * T.pl (j + 1) u ≤ T.node j (u + 1)
  n2 : ∀ u, 2 * κ + 12 * T.pl (j + 1) (u + 1) ≤ T.node j (u + 1)
  n3 : ∀ u, 2 * κ + 24 * T.pl (j + 1) u - 12 * T.pl (j + 1) (u + 1) ≤ T.node j (u + 1)
  S1 : 6 * (T.pr (12 * j + 35) + T.pv (12 * j + 35)) + 144 * bh + 144 * T.pv (12 * j + 24) + 73 * sh + bh' + T.pv (12 * j + 36) ≤ 1100 * κ
  S2 : T.pr (12 * j + 35) + T.pv (12 * j + 35) + 6 * sh ≤ 1100 * σ

/-- position of the square in cells -/
structure Place (τ d x2 y2 : ℝ) (i j : ℕ) (ξ η δ : ℝ) : Prop where
  D : Dir τ d
  ht : 1100 * τ ≤ 1
  hd : d = 4194304 * (12 - η)
  hx : x2 = 4194304 * (i + ξ + τ * (12 - η))
  hy : y2 = 4194304 * (12 * j + 24 + δ)
  η0 : 0 ≤ η
  η1 : η ≤ 6 * τ ^ 2
  ξ0 : 0 ≤ ξ
  ξ1 : ξ < 1
  i0 : 167 ≤ i
  i1 : i < 180
  δ0 : -(τ / 2) ≤ δ
  δ1 : δ ≤ 1 / 2
  hj : j ≤ 11

variable {T : Tab} {τ d x2 y2 ξ η δ : ℝ} {i j : ℕ}

/-- small numbers -/
theorem Place.small (H : Place τ d x2 y2 i j ξ η δ) : 0 < τ ∧ η ≤ 1 / 1000 ∧ 0 ≤ τ * (12 - η) ∧ τ * (12 - η) ≤ 12 * τ ∧ τ * (12 - η) ≤ 1 / 90 := by
  have t0 := H.D.t0; have ht := H.ht; have h0 := H.η0; have h1 := H.η1
  have h2 : η ≤ 1 / 1000 := by nlinarith
  refine ⟨t0, h2, mul_nonneg t0.le (by linarith), by nlinarith, by nlinarith⟩

theorem Place.x1 (H : Place τ d x2 y2 i j ξ η δ) : x2 - τ * d = 4194304 * (i + ξ) := by rw [H.hx, H.hd]; ring

theorem pr_drop (P : Per T) {j : ℕ} (hj : j ≤ 12) : T.pr (12 * j + 24) ≤ T.pr (12 * j + 23) := Finset.sum_le_sum fun i _ => P.hb j hj i
theorem pr_nonneg (k : ℕ) : 0 ≤ T.pr k := Finset.sum_nonneg fun i _ => pg_nonneg k i

theorem sum_block (f : ℕ → ℝ) (j : ℕ) : ∑ l ∈ Finset.range (12 * j + 35 + 1), f l = ∑ l ∈ Finset.range (12 * j + 23 + 1), f l + ∑ k ∈ Finset.range 12, f (12 * j + 24 + k) := by
  rw [show 12 * j + 35 + 1 = 12 * j + 24 + 12 by omega, show 12 * j + 23 + 1 = 12 * j + 24 by omega, Finset.sum_range_add]

/-- the first moment grows at most linearly -/
theorem mo_lip {n : ℕ} {a : ℕ → ℝ} (h : ∀ i, a (i + 12) = a i) (h0 : ∀ i, 0 ≤ a i) {b : ℝ} (hb : ∀ i, a i ≤ b) {i : ℕ} (hn : i + 14 < n) {ξ e : ℝ} (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    2 * mo n a (4194304 * (i + ξ + e)) ≤ 4194304 ^ 2 * ((1 - ξ) * mu12 a i + ξ * mu12 a (i + 1) + 24 * b * e) := by
  have m1 := mu12_succ h i
  have m2 := mu12_succ h (i + 1)
  have hs : 0 ≤ ∑ m ∈ Finset.range 12, a m := Finset.sum_nonneg fun i _ => h0 i
  have b1 := hb i; have b2 := hb (i + 1)
  rcases le_total (ξ + e) 1 with c | c
  · rw [mo_in h (by omega : i + 13 < n) (x := 4194304 * (i + ξ + e)) (by nlinarith) (by nlinarith)]
    have k1 := mul_nonneg e0 (by linarith : 0 ≤ mu12 a i + 24 * b - mu12 a (i + 1))
    nlinarith
  · rw [mo_in h (by omega : i + 1 + 13 < n) (x := 4194304 * (i + ξ + e)) (by push_cast; nlinarith) (by push_cast; nlinarith)]
    have k1 := mul_nonneg (by linarith : 0 ≤ ξ + e - 1) (by linarith : 0 ≤ mu12 a (i + 1) + 24 * b - mu12 a (i + 1 + 1))
    have k2 := mul_nonneg (by linarith : 0 ≤ 1 - ξ) (by linarith : 0 ≤ mu12 a i + 24 * b - mu12 a (i + 1))
    push_cast
    nlinarith

/-- the area -/
theorem area_part (h : TabOK T) (P : Per T) (H : Place τ d x2 y2 i j ξ η δ) {bh bh' m : ℝ} (hb : ∀ i, T.pg (12 * j + 24) i ≤ bh) (hb' : ∀ i, T.pg (12 * j + 36) i ≤ bh')
    (m0 : 0 ≤ m) (m1 : -(δ - η) ≤ m) :
    4194304 ^ 2 * (∑ k ∈ Finset.range 12, T.pr (12 * j + 24 + k) + T.pr (12 * j + 36) * (δ - η) - (T.pr (12 * j + 35) - T.pr (12 * j + 36)) * m - T.pr (12 * j + 24) * δ
      + τ * ((1 - ξ) * (mu12 (T.pg (12 * j + 36)) i - mu12 (T.pg (12 * j + 24)) i) / 2 + ξ * (mu12 (T.pg (12 * j + 36)) (i + 1) - mu12 (T.pg (12 * j + 24)) (i + 1)) / 2
        - 12 * bh * (τ * (12 - η)) - 12 * η * bh'))
      ≤ ∫ q in sq (x2 + τ * y2) (y2 - τ * x2) τ (ell τ), gd T.s T.dens q.1 q.2 := by
  obtain ⟨t0, η2, e0, e1, e2⟩ := H.small
  have hx1 := H.x1
  obtain ⟨D, ht, hd, hx, hy, η0, η1, ξ0, ξ1, i0, i1, δ0, δ1, hj⟩ := H
  have ξ1 := ξ1.le
  have hjr : (j:ℝ) ≤ 11 := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have ir0 : (167:ℝ) ≤ i := by exact_mod_cast i0
  have ir1 : (i:ℝ) + 1 ≤ 180 := by exact_mod_cast i1
  have hs : T.s = 372 := P.s
  have hed : τ * d = 4194304 * (τ * (12 - η)) := by rw [hd]; ring
  have key := strip_area (x2 := x2) (y2 := y2) D (n := T.s) (g := T.dens) T.dens_nonneg
  have r1 := rows_low (x2 := x2) (y2 := y2) P D (by rw [hx1]; linarith) (by rw [hx]; linarith) (by rw [hy]; linarith) (by rw [hy, hd]; linarith)
  have r2 := bot_low (x2 := x2) (y2 := y2) h P D (j := j) (by omega) (by rw [hx]; linarith) (by rw [hx]; linarith) (by rw [hy]; linarith) (by rw [hy, hed]; linarith)
  have r3 := top_low (x2 := x2) (y2 := y2) h P D (j := j + 1) (by omega) (bm := bh') (fun i => by rw [show 12 * (j + 1) + 24 = 12 * j + 36 by ring]; exact hb' i) (by rw [hx1]; linarith) (by rw [hx1]; linarith)
    (by push_cast; rw [hy, hd]; linarith) (by push_cast; rw [hy, hed, hd]; linarith)
  rw [show 12 * (j + 1) + 24 = 12 * j + 36 by ring] at r3
  -- the rows
  have a1 := Stp_lo (n := T.s) (a := T.pr) (k := 12 * j + 35) (x := y2 + d) (r := δ - η) (w := δ - η) (m := m) (by omega) (by have := pr_drop P (j := j + 1) (by omega); rwa [show 12 * (j + 1) + 24 = 12 * j + 35 + 1 by ring, show 12 * (j + 1) + 23 = 12 * j + 35 by ring] at this)
    (by rw [hy, hd]; push_cast; ring) (by linarith) (by linarith) le_rfl m0 m1
  have a2 := Stp_up (n := T.s) (a := T.pr) (k := 12 * j + 23) (x := y2 + τ * d) (r := δ + τ * (12 - η)) (by omega) (pr_drop P (by omega)) (by rw [hy, hed]; push_cast; ring) (by linarith) (by linarith)
  rw [sum_block] at a1
  rw [show 12 * j + 35 + 1 = 12 * j + 36 from rfl, show 12 * j + 23 + 1 = 12 * j + 24 from rfl] at a1
  rw [show 12 * j + 23 + 1 = 12 * j + 24 from rfl] at a2
  -- the moments
  have m1 := mo_in (pg_per (T := T) (12 * j + 36)) (n := T.s) (i := i) (by omega) (x := x2 - τ * d) (by rw [hx1]; linarith) (by rw [hx1]; linarith)
  have m2 := mo_lip (pg_per (T := T) (12 * j + 24)) (pg_nonneg _) hb (n := T.s) (i := i) (by omega) ξ0 ξ1 e0 (by linarith)
  rw [← hx] at m2
  have m1' : 2 * mo T.s (T.pg (12 * j + 36)) (x2 - τ * d) = 4194304 ^ 2 * ((1 - ξ) * mu12 (T.pg (12 * j + 36)) i + ξ * mu12 (T.pg (12 * j + 36)) (i + 1)) := by rw [m1, hx1]; ring
  have eβ : ∑ m ∈ Finset.range 12, T.pg (12 * j + 24) m = T.pr (12 * j + 24) := rfl
  rw [eβ] at r2
  generalize mo T.s (T.pg (12 * j + 36)) (x2 - τ * d) = M1 at *
  generalize mo T.s (T.pg (12 * j + 24)) x2 = M2 at *
  have q1 := mul_le_mul_of_nonneg_left m2 t0.le
  have q2 : τ * (2 * M1) = τ * _ := congrArg (fun z => τ * z) m1'
  have q3 : τ * (d * (4194304 * T.pr (12 * j + 24)) - M2) = 4194304 ^ 2 * (τ * (12 - η) * T.pr (12 * j + 24)) - τ * M2 := by rw [hd]; ring
  have q4 : τ * (M1 - 12 * 4194304 * (12 * 4194304 - d) * bh') = τ * M1 - 4194304 ^ 2 * (τ * (12 * η * bh')) := by rw [hd]; ring
  rw [q3] at r2
  rw [q4] at r3
  have q5 : 4194304 * (Stp T.s T.pr (y2 + d) - Stp T.s T.pr (y2 + τ * d)) ≤ ∫ y in y2 + τ * d..y2 + d, ∫ x in x2 - τ * (y - y2)..x2 - τ * (y - y2) + 12 * 4194304, gd T.s T.dens x y := r1
  linarith
end SqCover
