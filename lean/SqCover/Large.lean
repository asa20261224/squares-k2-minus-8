import SqCover.Shift
import SqWall.PerCheck
import SqCover.Theorem
/-! The tables for all containers of side `K ≥ 26`, made from the table for `K = 27`, and their comparison by a translation. -/
namespace SqCover
open MeasureTheory Set

/-- cell of the table for 27 that has the density of cell `i` of the table for `K`: a cell close to a wall keeps its distance to the wall, the others go to the
central column of the pattern -/
def phi (K i : ℕ) : ℕ :=
  if i < 24 ∨ 12 * K + 24 ≤ i then 0
  else if min (i - 24) (12 * K + 23 - i) < 144 then 24 + min (i - 24) (12 * K + 23 - i) else 168 + min (i - 24) (12 * K + 23 - i) % 12
/-- the same for the lines -/
def psi (K I : ℕ) : ℕ := min (min I (K - I)) 12

theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) {x : ℕ} (h : x < n) : (Array.ofFn f).getD x 0 = f ⟨x, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; simp [h]

/-- a table from a function -/
def mat (n s : ℕ) (f : ℕ → ℕ → ℕ) : Array ℕ := Array.ofFn (n := n * s) fun x => f (x / s) (x % s)

theorem at'_mat {n s i k : ℕ} (f : ℕ → ℕ → ℕ) (hi : i < n) (hk : k < s) : at' (mat n s f) s i k = f i k := by
  have hs : 0 < s := by omega
  have h : i * s + k < n * s := by
    calc i * s + k < i * s + s := by omega
      _ = (i + 1) * s := by ring
      _ ≤ n * s := Nat.mul_le_mul_right _ hi
  have e1 : (i * s + k) / s = i := by rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
  have e2 : (i * s + k) % s = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  unfold at' mat
  rw [ofFn_getD _ h]
  simp only [e1, e2]

/-- the table for `K` -/
def tabK (T : Tab) (K : ℕ) : Tab where
  K := K
  sc := T.sc
  s := 12 * K + 48
  g := mat (12 * K + 48) (12 * K + 48) fun i k => at' T.g T.s (phi K i) (phi K k)
  z := #[]
  f := #[]
  m := #[]
  zp := #[]
  zn := #[]
  c3 := #[]
  ld := mat K (12 * K + 48) fun I k => if I = 0 then 0 else at' T.ld T.s (psi K I) (phi K k)
  lz := #[]

theorem g_tabK (T : Tab) (K : ℕ) {i k : ℕ} (hi : i < (tabK T K).s) (hk : k < (tabK T K).s) : at' (tabK T K).g (tabK T K).s i k = at' T.g T.s (phi K i) (phi K k) := by
  have e1 : (tabK T K).s = 12 * K + 48 := rfl
  have e2 : (tabK T K).g = mat (12 * K + 48) (12 * K + 48) fun i k => at' T.g T.s (phi K i) (phi K k) := by simp only [tabK]
  rw [e1] at hi hk
  rw [e1, e2, at'_mat _ hi hk]

theorem ld_tabK (T : Tab) (K : ℕ) {I k : ℕ} (hi : I < K) (hk : k < (tabK T K).s) :
    at' (tabK T K).ld (tabK T K).s I k = if I = 0 then 0 else at' T.ld T.s (psi K I) (phi K k) := by
  have e1 : (tabK T K).s = 12 * K + 48 := rfl
  have e2 : (tabK T K).ld = mat K (12 * K + 48) fun I k => if I = 0 then 0 else at' T.ld T.s (psi K I) (phi K k) := by simp only [tabK]
  rw [e1] at hk
  rw [e1, e2, at'_mat _ hi hk]

theorem phi_lt (K i : ℕ) : phi K i < 180 := by unfold phi; split_ifs <;> omega
theorem phi_refl {K i : ℕ} (hi : i < 12 * K + 48) : phi K (12 * K + 48 - 1 - i) = phi K i := by
  unfold phi
  by_cases h : i < 24 ∨ 12 * K + 24 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have : min (12 * K + 48 - 1 - i - 24) (12 * K + 23 - (12 * K + 48 - 1 - i)) = min (i - 24) (12 * K + 23 - i) := by omega
    rw [this]

theorem tabK_sym {T : Tab} (hy : TabSym T) (hT : T.K = 27) (K : ℕ) : TabSym (tabK T K) := by
  have hs : T.s = 372 := by rw [hy.s, hT]
  refine ⟨rfl, fun i hi k hk => ?_, fun i hi k hk => ?_, fun k hk => ?_, fun I hI h0 k hk => ?_, fun I hI k hk => ?_⟩
  · rw [g_tabK T K hi hk, g_tabK T K hk hi]
    exact hy.sym _ (by have := phi_lt K i; omega) _ (by have := phi_lt K k; omega)
  · rw [g_tabK T K (by omega) hk, g_tabK T K hi hk]
    congr 1; exact phi_refl hi
  · rcases Nat.eq_zero_or_pos K with h | h
    · subst h; unfold at'; change (mat 0 _ _).getD _ 0 = 0; unfold mat; simp [Array.getD_eq_getD_getElem?]
    · rw [ld_tabK T K h hk]; simp
  · have hI : I < K := hI
    change at' (tabK T K).ld (tabK T K).s (K - I) k = _
    rw [ld_tabK T K (by omega) hk, ld_tabK T K hI hk, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    congr 1; unfold psi; omega
  · have hI : I < K := hI
    rw [ld_tabK T K hI (by omega), ld_tabK T K hI hk]
    split_ifs
    · rfl
    · congr 1; exact phi_refl hk

/-- the central columns of the table for 27 -/
structure Mid (T : Tab) : Prop where
  F1 : ∀ i, 168 ≤ i → i < 204 → ∀ k < 204, at' T.g T.s i k = at' T.g T.s (168 + i % 12) k
  F2 : ∀ u < 12, ∀ k < 204, at' T.g T.s (168 + (11 - u)) k = at' T.g T.s (168 + u) k
  F3 : ∀ k, 24 ≤ k → k < 204 → at' T.g T.s 168 k ≤ at' T.g T.s 167 k
  L0 : ∀ I, 12 ≤ I → I < 16 → ∀ k < 204, at' T.ld T.s I k = at' T.ld T.s 12 k
  L1 : ∀ I ≤ 12, ∀ k, 168 ≤ k → k < 204 → at' T.ld T.s I k = at' T.ld T.s I (168 + k % 12)
  L2 : ∀ I ≤ 12, ∀ u < 12, at' T.ld T.s I (168 + (11 - u)) = at' T.ld T.s I (168 + u)
  L3 : ∀ I ≤ 12, at' T.ld T.s I 168 ≤ at' T.ld T.s I 167
  C : ∀ i, 167 ≤ i → i < 180 → ∀ k, 167 ≤ k → k < 180 → T.sc ≤ at' T.g T.s i k

theorem midOK_sound {T : Tab} (h : midOK T = true) : Mid T := by
  unfold midOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i i0 i1 k hk => ?_, fun u hu k hk => (h1 k hk).1.1.2 u hu, fun k k0 k1 => ((h1 k k1).1.2).resolve_left (by omega), fun I i0 i1 k hk => ?_,
    fun I hI k k0 k1 => ?_, fun I hI u hu => (h2 I (by omega)).1.2 u hu, fun I hI => (h2 I (by omega)).2, fun i i0 i1 k k0 k1 => ?_⟩
  · have := (h1 k hk).1.1.1 (i - 168) (by omega)
    rwa [show 168 + (i - 168) = i by omega, show (i - 168) % 12 = i % 12 by omega] at this
  · have := (h1 k hk).2 (I - 12) (by omega)
    rwa [show 12 + (I - 12) = I by omega] at this
  · have := (h2 I (by omega)).1.1 (k - 168) (by omega)
    rwa [show 168 + (k - 168) = k by omega, show (k - 168) % 12 = k % 12 by omega] at this
  · have := h3 (i - 167) (by omega) (k - 167) (by omega)
    rwa [show 167 + (i - 167) = i by omega, show 167 + (k - 167) = k by omega] at this

/-- cell `i'` of the table for 27 corresponds to cell `i` of the table for `K` -/
def Adm (K i' i : ℕ) : Prop := (i' = i ∧ 24 ≤ i ∧ i < 168) ∨ (168 ≤ i' ∧ i' < 204 ∧ i % 12 = i' % 12 ∧ 168 ≤ i ∧ i + 120 ≤ 12 * K)

theorem phi_adm {K i' i : ℕ} (hK : 26 ≤ K) (h : Adm K i' i) :
    (phi K i = i' ∧ i' < 168) ∨ (168 ≤ i' ∧ i' < 204 ∧ ((phi K i = 168 + i' % 12) ∨ phi K i = 168 + (11 - i' % 12) ∨ (phi K i = 167 ∧ i' % 12 = 0))) := by
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · left; refine ⟨?_, h2⟩
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    omega
  · right; refine ⟨h1, h2, ?_⟩
    unfold phi
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    by_cases h6 : min (i - 24) (12 * K + 23 - i) < 144
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]
      right; right; constructor <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)]
      rcases le_total (i - 24) (12 * K + 23 - i) with h7 | h7
      · left; rw [min_eq_left h7]; omega
      · right; left; rw [min_eq_right h7]; omega

variable {T : Tab}

theorem col_adm (M : Mid T) {K i' i : ℕ} (hK : 26 ≤ K) (h : Adm K i' i) {k : ℕ} (k0 : 24 ≤ k) (k1 : k < 204) : at' T.g T.s i' k ≤ at' T.g T.s (phi K i) k := by
  rcases phi_adm hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩
  · rw [h1]
  · rw [h3, ← M.F1 i' h1 h2 k k1]
  · rw [h3, M.F2 _ (Nat.mod_lt _ (by norm_num)) k k1, ← M.F1 i' h1 h2 k k1]
  · rw [h3, M.F1 i' h1 h2 k k1, h4]; exact M.F3 k k0 k1

theorem Adm.lt {K i' i : ℕ} (h : Adm K i' i) : 24 ≤ i' ∧ i' < 204 := by rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
theorem phi_ge {K i' i : ℕ} (hK : 26 ≤ K) (h : Adm K i' i) : 24 ≤ phi K i := by
  have := h.lt
  rcases phi_adm hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩ <;> omega

theorem cell_adm (hy : TabSym T) (hT : T.K = 27) (M : Mid T) {K i' i k' k : ℕ} (hK : 26 ≤ K) (hi : Adm K i' i) (hk : Adm K k' k) :
    at' T.g T.s i' k' ≤ at' T.g T.s (phi K i) (phi K k) := by
  have hs : T.s = 372 := by rw [hy.s, hT]
  have a := hi.lt; have b := hk.lt; have c := phi_lt K i; have d := phi_lt K k; have e := phi_ge hK hi
  refine (col_adm M hK hi b.1 b.2).trans ?_
  rw [hy.sym _ (by omega) _ (by omega), hy.sym (phi K i) (by omega) _ (by omega)]
  exact col_adm M hK hk e (by omega)

theorem row_adm (M : Mid T) {K k' k : ℕ} (hK : 26 ≤ K) (h : Adm K k' k) {I : ℕ} (hI : I ≤ 12) : at' T.ld T.s I k' ≤ at' T.ld T.s I (phi K k) := by
  rcases phi_adm hK h with ⟨h1, _⟩ | ⟨h1, h2, h3 | h3 | ⟨h3, h4⟩⟩
  · rw [h1]
  · rw [h3, ← M.L1 I hI k' h1 h2]
  · rw [h3, M.L2 I hI _ (Nat.mod_lt _ (by norm_num)), ← M.L1 I hI k' h1 h2]
  · rw [h3, M.L1 I hI k' h1 h2, h4]; exact M.L3 I hI

theorem line_adm (M : Mid T) {K k' k I' I : ℕ} (hK : 26 ≤ K) (h : Adm K k' k) (hI : (I' = I ∧ I ≤ 12) ∨ (12 ≤ I' ∧ I' < 16 ∧ 12 ≤ I ∧ I + 12 ≤ K)) :
    at' T.ld T.s I' k' ≤ at' T.ld T.s (psi K I) (phi K k) := by
  rcases hI with ⟨rfl, h1⟩ | ⟨h1, h2, h3, h4⟩
  · rw [show psi K I' = I' by unfold psi; omega]; exact row_adm M hK h h1
  · rw [show psi K I = 12 by unfold psi; omega, M.L0 I' h1 h2 k' h.lt.2]; exact row_adm M hK h le_rfl
end SqCover
