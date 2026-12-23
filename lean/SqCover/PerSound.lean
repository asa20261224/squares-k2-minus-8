import SqWall.PerCheck
import SqCover.Strip
/-! The tests of the pattern imply the conditions of `strip_place`. -/
namespace SqCover

variable {T : Tab}

theorem cast_sum12 (f : ℕ → ℕ) : ((sum12 f : ℕ) : ℝ) = ∑ m ∈ Finset.range 12, (f m : ℝ) := by
  unfold sum12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    List.nil_append]
  push_cast; ring

theorem pg_cast (k i : ℕ) : T.pg k i = pgN T k i := rfl
theorem pl_cast (j i : ℕ) : T.pl j i = plN T j i := rfl
theorem pv_cast (k : ℕ) : T.pv k = pvN T k := rfl
theorem pr_cast (k : ℕ) : T.pr k = prN T k := by unfold prN; rw [cast_sum12]; rfl
theorem mu_cast (k u : ℕ) : mu12 (T.pg k) u = muN T k u := by
  unfold muN mu12; rw [cast_sum12]; apply Finset.sum_congr rfl; intro m _; push_cast; rw [pg_cast]
theorem vnode_cast (a b u : ℕ) : vnode a b u = vnodeN a b u := by unfold vnode vnodeN; generalize u % 12 = w; split_ifs <;> push_cast <;> ring
theorem node_cast (j u : ℕ) : T.node j u = nodeN T j u := by
  unfold Tab.node nodeN; rw [mu_cast, mu_cast, pv_cast, pv_cast, vnode_cast]; push_cast; ring

theorem pgN_mod (k u r : ℕ) : pgN T k (u % 12 + r) = pgN T k (u + r) := by unfold pgN; rw [show (u % 12 + r) % 12 = (u + r) % 12 by omega]
theorem plN_mod (j u r : ℕ) : plN T j (u % 12 + r) = plN T j (u + r) := by unfold plN; rw [show (u % 12 + r) % 12 = (u + r) % 12 by omega]
theorem muN_mod (k u r : ℕ) : muN T k (u % 12 + r) = muN T k (u + r) := by
  unfold muN; congr 1; funext m; rw [Nat.add_assoc, pgN_mod, Nat.add_assoc]
theorem nodeN_mod (j u r : ℕ) : nodeN T j (u % 12 + r) = nodeN T j (u + r) := by
  unfold nodeN; rw [muN_mod, muN_mod]; congr 1; congr 1; unfold vnodeN; rw [show (u % 12 + r) % 12 = (u + r) % 12 by omega]

theorem rowOK_sound {j : ℕ} (h : rowOK T j = true) : ∃ κ σ bh bh' sh, StripRow T j κ σ bh bh' sh := by
  unfold rowOK at h
  generalize rowNum T j = q at h
  obtain ⟨κ, σ, bh, bh', sh⟩ := q
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have f0 : ∀ u : ℕ, u % 12 < 12 := fun u => Nat.mod_lt _ (by norm_num)
  have gg : ∀ k u, pgN T k (u % 12) = pgN T k u := fun k u => pgN_mod k u 0
  have ll : ∀ k u, plN T k (u % 12) = plN T k u := fun k u => plN_mod k u 0
  have nn : ∀ u, nodeN T j (u % 12) = nodeN T j u := fun u => nodeN_mod j u 0
  refine ⟨(κ : ℝ) / 2, σ, bh, bh', sh, ⟨?_, ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun hj u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, ?_, ?_⟩⟩
  · simp only [pr_cast, pv_cast, pl_cast, ← cast_sum12]; exact_mod_cast h1
  · simp only [pr_cast, pv_cast]; exact_mod_cast h2
  · have := (h3 _ (f0 u)).1.1.1.1.1.1.1; rw [gg] at this; rw [pg_cast]; exact_mod_cast this
  · have := (h3 _ (f0 u)).1.1.1.1.1.1.2; rw [gg] at this; rw [pg_cast]; exact_mod_cast this
  · have := (h3 _ (f0 u)).1.1.1.1.1.2; rw [ll] at this; rw [pl_cast]; exact_mod_cast this
  · have := ((h3 _ (f0 u)).1.1.1.1.2).resolve_left hj; rw [ll, ll] at this; rw [pl_cast, pl_cast]; exact_mod_cast this
  · have := (h3 _ (f0 u)).1.1.1.2; rw [ll, nn] at this; rw [pl_cast, node_cast]
    have : ((κ + 12 * plN T (j + 1) u : ℤ) : ℝ) ≤ nodeN T j u := by exact_mod_cast this
    push_cast at this; linarith
  · have := (h3 _ (f0 u)).1.1.2; rw [ll, nodeN_mod] at this; rw [pl_cast, node_cast]
    have : ((κ + 12 * plN T (j + 1) u : ℤ) : ℝ) ≤ nodeN T j (u + 1) := by exact_mod_cast this
    push_cast at this; linarith
  · have := (h3 _ (f0 u)).1.2; rw [plN_mod, nodeN_mod] at this; rw [pl_cast, node_cast]
    have : ((κ + 12 * plN T (j + 1) (u + 1) : ℤ) : ℝ) ≤ nodeN T j (u + 1) := by exact_mod_cast this
    push_cast at this; linarith
  · have := (h3 _ (f0 u)).2; rw [ll, plN_mod, nodeN_mod] at this; rw [pl_cast, pl_cast, node_cast]
    have : ((κ + 24 * plN T (j + 1) u - 12 * plN T (j + 1) (u + 1) : ℤ) : ℝ) ≤ nodeN T j (u + 1) := by exact_mod_cast this
    push_cast at this; linarith
  · simp only [pr_cast, pv_cast]
    have : ((2 * (6 * ((prN T (12 * j + 35) : ℤ) + pvN T (12 * j + 35)) + 144 * bh + 144 * pvN T (12 * j + 24) + 73 * sh + bh' + pvN T (12 * j + 36)) : ℤ) : ℝ) ≤ ((1100 * κ : ℤ) : ℝ) := by exact_mod_cast h4
    push_cast at this; linarith
  · simp only [pr_cast, pv_cast]; exact_mod_cast h5

theorem perOK_sound (h : perOK T = true) : Per T := by
  unfold perOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, fun i i0 i1 k hk => ?_, fun j hj i i0 i1 => ?_, fun I i0 i1 k hk => ?_, fun j hj i => ?_, fun j hj => ?_⟩
  · have := h3 (i - 167) (by omega) k hk
    rw [show 167 + (i - 167) = i by omega] at this
    unfold Tab.dens; rw [pg_cast]; exact_mod_cast this
  · have := h4 j (by omega) (i - 167) (by omega)
    rw [show 167 + (i - 167) = i by omega] at this
    rw [pl_cast]; exact_mod_cast this
  · have := h5 (I - 12) (by omega) k hk
    rw [show 12 + (I - 12) = I by omega] at this
    rw [pv_cast]; exact_mod_cast this
  · have := h6 j (by omega) (i % 12) (Nat.mod_lt _ (by norm_num))
    rw [show ∀ k, pgN T k (i % 12) = pgN T k i from fun k => pgN_mod k i 0, show ∀ k, pgN T k (i % 12) = pgN T k i from fun k => pgN_mod k i 0] at this
    rw [pg_cast, pg_cast]; exact_mod_cast this
  · rw [pv_cast, pv_cast]; exact_mod_cast h7 j (by omega)
end SqCover
