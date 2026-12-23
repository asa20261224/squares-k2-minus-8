(* Main.v -- one finite statement about the board of side 27 gives s(K^2 - 8) = K for every K >= 26. *)
From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From Coq Require Import NArith.
From mathcomp Require Import zify.
From mathcomp Require Import ring lra.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
From Coq Require Import NArithRing.
Require Import SumN Packing Grid Board Finite Classes Mass Window Transfer Family.

Section Mass27.
Local Open Scope N_scope.
Variables (A : nat * nat -> nat * nat -> N) (L : nat -> nat * nat -> N).
(* the coefficients of the total mass as a polynomial in m = K - 24 *)
Definition alpha : N := Es (fun c => Es (A c)) + 24 * Es (L 12%nat).
Definition beta : N := 2 * Cs (fun c => Es (A c)) + 2 * Es (fun c => Cs (A c)) + 24 * (Ls (fun a => Es (L a)) + 2 * Cs (L 12%nat) + Es (L 12%nat)).
Definition gamma : N := 4 * Cs (fun c => Cs (A c)) + 24 * (2 * Ls (fun a => Cs (L a)) + 2 * Cs (L 12%nat)).

Lemma cells_poly m : sumN (fun i => sumN (fun j => A (cl (m + 24) i) (cl (m + 24) j)) (12 * (m + 24))) (12 * (m + 24)) =
    2 * (2 * Cs (fun c => Cs (A c)) + N.of_nat m * Cs (fun c => Es (A c))) + N.of_nat m * (2 * Es (fun c => Cs (A c)) + N.of_nat m * Es (fun c => Es (A c))).
Proof.
have inner c : sumN (fun j => A c (cl (m + 24) j)) (12 * (m + 24)) = 2 * Cs (A c) + N.of_nat m * Es (A c) by exact: sum_cells.
rewrite (sumN_ext (g := fun i => 2 * Cs (A (cl (m + 24) i)) + N.of_nat m * Es (A (cl (m + 24) i)))) => [|i _]; last exact: inner.
rewrite (sum_cells (fun c => 2 * Cs (A c) + N.of_nat m * Es (A c)) m); congr (_ * _ + _ * _).
  exact: (Cs_lin (fun c => Cs (A c)) (fun c => Es (A c))).
exact: (Es_lin (fun c => Cs (A c)) (fun c => Es (A c))).
Qed.
Lemma lines_poly m : sumN (fun I => sumN (fun j => L (li (m + 24) I) (cl (m + 24) j)) (12 * (m + 24))) (m + 24) =
    2 * Ls (fun a => Cs (L a)) + N.of_nat m * Ls (fun a => Es (L a)) + (N.of_nat m + 1) * (2 * Cs (L 12%nat) + N.of_nat m * Es (L 12%nat)).
Proof.
have inner a : sumN (fun j => L a (cl (m + 24) j)) (12 * (m + 24)) = 2 * Cs (L a) + N.of_nat m * Es (L a) by exact: sum_cells.
rewrite (sumN_ext (g := fun I => 2 * Cs (L (li (m + 24) I)) + N.of_nat m * Es (L (li (m + 24) I)))) => [|I _]; last exact: inner.
rewrite (sum_lines (fun a => 2 * Cs (L a) + N.of_nat m * Es (L a)) m); congr (_ + _).
exact: (Ls_lin (fun a => Cs (L a)) (fun a => Es (L a))).
Qed.
Lemma poly_eq (M a b c d e f g h : N) :
  2 * (2 * a + M * b) + M * (2 * c + M * d) + 24 * (2 * e + M * f + (M + 1) * (2 * g + M * h)) =
  (d + 24 * h) * (M * M) + (2 * b + 2 * c + 24 * (f + 2 * g + h)) * M + (4 * a + 24 * (2 * e + 2 * g)).
Proof. ring. Qed.
Lemma mass_poly m : massN (12 * (m + 24)) (m + 24) (WK A (m + 24)) (TK L (m + 24)) =
  alpha * (N.of_nat m * N.of_nat m) + beta * N.of_nat m + gamma.
Proof.
have E (x y x' y' : N) : x = x' -> y = y' -> x + 24 * y = x' + 24 * y' by move=> -> ->.
exact: (etrans (E _ _ _ _ (cells_poly m) (lines_poly m)) (poly_eq _ _ _ _ _ _ _ _ _)).
Qed.

(* the total mass of the board of side K is less than K^2 - 8 if three numbers are small enough *)
Definition U : N := 144 * two32.
Definition mass_check : bool := [&& alpha <=? U, beta <=? 48 * U & gamma <? 568 * U].
Lemma small_poly (a b c u M : N) : a <= u -> b <= 48 * u -> c < 568 * u -> a * (M * M) + b * M + c < (M * M + 48 * M + 568) * u.
Proof. by move=> h1 h2 h3; nia. Qed.
Lemma side_eq m : N.of_nat ((m + 24) * (m + 24) - 8)%nat = N.of_nat m * N.of_nat m + 48 * N.of_nat m + 568.
Proof. by lia. Qed.
Lemma check3 (a b c u : N) : [&& a <=? u, b <=? 48 * u & c <? 568 * u] -> [/\ a <= u, b <= 48 * u & c < 568 * u].
Proof. by move=> /and3P[h1 h2 h3]; split; [exact/N.leb_le | exact/N.leb_le | exact/N.ltb_lt]. Qed.
Lemma final_cmp (mass a b c u M s : N) : mass = a * (M * M) + b * M + c -> s = M * M + 48 * M + 568 ->
  [&& a <=? u, b <=? 48 * u & c <? 568 * u] -> (mass <? s * u) = true.
Proof. by move=> -> -> /check3[h1 h2 h3]; apply/N.ltb_lt; exact: small_poly. Qed.
Lemma mass_small_m m : mass_check -> (massN (12 * (m + 24)) (m + 24) (WK A (m + 24)) (TK L (m + 24)) <? N.of_nat ((m + 24) * (m + 24) - 8)%nat * U) = true.
Proof. exact (final_cmp (mass_poly m) (side_eq m)). Qed.
Lemma mass_small K : mass_check -> (26 <= K)%nat -> (massN (12 * K) K (WK A K) (TK L K) <? N.of_nat (K * K - 8)%nat * U) = true.
Proof.
move=> ck K26; have [m ->] : exists m, K = (m + 24)%nat by exists (K - 24)%nat; rewrite subnK // (leq_trans _ K26).
exact: mass_small_m.
Qed.
End Mass27.

Section Final.
Variable R : realType.
Variables (A : nat * nat -> nat * nat -> N) (L : nat -> nat * nat -> N).
(* If the board of side 27 gives every closed unit square in (0,27)^2 at least 1 and passes the mass check, then s(K^2 - 8) = K for all K >= 26. *)
Theorem family_optimal (K0 : nat) : K0 = 27%nat -> mass_check A L ->
  (forall q : usq R, closed_sq q `<=` obox K0%:R -> (1 <= bd R A L K0 (closed_sq q))%E) ->
  forall K, (26 <= K)%nat -> optimal (K * K - 8)%nat (K%:R : R).
Proof.
move=> K0E ck cov K K26; have ms := mass_small ck K26.
have small : (K * K - 8 <= K * K)%nat by exact: leq_subr.
apply: (board_optimal small ms) => q /(transfer A L K0E K26)[q' [ins le]].
exact: le_trans (cov q' ins) le.
Qed.
End Final.
Print Assumptions family_optimal.
