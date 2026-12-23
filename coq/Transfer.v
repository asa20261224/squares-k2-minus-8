(* Transfer.v -- a unit square in the container of side K >= 26 has at least the measure of a translate of it in the container of side 27. *)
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
Require Import Packing Grid Board Finite Classes Window.

Section Sums.
Variable R : realType.
Local Open Scope ereal_scope.
Lemma sum_inj (n N : nat) (P : pred nat) (phi : nat -> nat) (F : nat -> \bar R) :
  (forall i, 0 <= F i) -> (forall i, P i -> (phi i < N)%nat) -> (forall i j, P i -> P j -> phi i = phi j -> i = j) ->
  \sum_(i < n | P i) F (phi i) <= \sum_(j < N) F j.
Proof.
move=> F0 lt inj; pose s := [seq phi i | i <- iota 0 n & P i].
have -> : \sum_(i < n | P i) F (phi i) = \sum_(j <- s) F j.
  by rewrite /s big_map big_filter -(big_mkord P (fun i => F (phi i))) /index_iota subn0.
have us : uniq s.
  rewrite map_inj_in_uniq ?filter_uniq ?iota_uniq // => i j; rewrite !mem_filter => /andP[Pi _] /andP[Pj _]; exact: inj.
have ss : {subset s <= iota 0 N}.
  by move=> j /mapP[i]; rewrite mem_filter mem_iota => /andP[Pi _] ->; rewrite mem_iota /= add0n lt.
rewrite -(big_mkord xpredT F) /index_iota subn0 [X in _ <= X](bigID (mem s)) /=.
have -> : \sum_(j <- s) F j = \sum_(j <- iota 0 N | j \in s) F j.
  rewrite -[RHS]big_filter; apply: (perm_big [seq j <- iota 0 N | j \in s]); apply: uniq_perm => //; first by rewrite filter_uniq ?iota_uniq.
  by move=> j; rewrite mem_filter; case js : (j \in s) => //=; rewrite ss.
by rewrite lee_addl // sume_ge0.
Qed.

(* two indices; terms outside the domain of the two maps vanish *)
Lemma sum_inj2 (n1 n2 N1 N2 : nat) (P Q : pred nat) (f g : nat -> nat) (F G : nat -> nat -> \bar R) :
  (forall i j, 0 <= G i j) -> (forall i, P i -> (f i < N1)%nat) -> (forall i j, P i -> P j -> f i = f j -> i = j) ->
  (forall i, Q i -> (g i < N2)%nat) -> (forall i j, Q i -> Q j -> g i = g j -> i = j) ->
  (forall i j, F i j != 0 -> P i /\ Q j) -> (forall i j, P i -> Q j -> F i j = G (f i) (g j)) ->
  \sum_(i < n1) \sum_(j < n2) F i j <= \sum_(i < N1) \sum_(j < N2) G i j.
Proof.
move=> G0 f1 f2 g1 g2 nz E.
have -> : \sum_(i < n1) \sum_(j < n2) F i j = \sum_(i < n1 | P i) \sum_(j < n2 | Q j) G (f i) (g j).
  rewrite (bigID (fun i : 'I_n1 => P i)) /= [X in _ + X]big1 ?adde0 => [|i /negP Pi]; last first.
    by rewrite big1 // => j _; apply/eqP; apply: contra_notT Pi => /nz[].
  apply: eq_bigr => i Pi; rewrite (bigID (fun j : 'I_n2 => Q j)) /= [X in _ + X]big1 ?adde0 => [|j /negP Qj]; last first.
    by apply/eqP; apply: contra_notT Qj => /nz[].
  by apply: eq_bigr => j Qj; exact: E.
apply: (@le_trans _ _ (\sum_(i < n1 | P i) \sum_(j < N2) G (f i) j)).
  by apply: lee_sum => i Pi; exact: (@sum_inj n2 N2 Q g (G (f i))).
by apply: (@sum_inj n1 N1 P f (fun i => \sum_(j < N2) G i j)) => // i; exact: sume_ge0.
Qed.
End Sums.
