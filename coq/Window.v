(* Window.v -- one coordinate: an interval of length at most 3/2 in (0,K) can be moved by whole units into (0,27) so that all classes agree. *)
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
Require Import Packing Grid Board Finite Classes.

Section Window.
Variable R : realType.
Definition in_cell (x : R) (i : nat) : Prop := i%:R <= 12%:R * x < i%:R + 1.

Lemma nat_floor (x : R) : 0 <= x -> exists f : nat, f%:R <= x < f%:R + 1.
Proof.
move=> x0; have ex : exists n : nat, x < n%:R by eexists; exact: archi_boundP x0.
have := ex_minnP ex; case: ex_minnP => -[|m] h1 h2 _.
  by move: h1; rewrite ltNge x0.
exists m; rewrite natr1 h1 andbT leNgt; apply/negP => H.
by have := h2 m H; rewrite ltnn.
Qed.

Lemma window (K : nat) (lo hi : R) : (26 <= K)%nat -> 0 < lo -> hi < K%:R -> lo <= hi -> hi - lo <= 3%:R / 2%:R ->
  exists a b : nat,
  [/\ forall x, lo <= x <= hi -> 0 < x + b%:R - a%:R < 27%:R,
      forall x i, lo <= x <= hi -> in_cell (x + b%:R - a%:R) i -> cell_ok K a b i
    & forall I : nat, lo <= I%:R + a%:R - b%:R <= hi -> line_ok K a b I].
Proof.
move=> K26 lo0 hiK lohi len; have K26' : 26%:R <= K%:R :> R by rewrite ler_nat.
have [l12|l12] := ltP lo 12%:R.
- (* near the left wall *)
  exists 0%nat, 0%nat; split => [x /andP[x1 x2]|x i /andP[x1 x2] /andP[c1 c2]|I /andP[c1 c2]].
  + by apply/andP; split; lra.
  + by apply: left_cell => //; rewrite -(ltr_nat R); lra.
  + by apply: left_line => //; rewrite -(ltr_nat R); lra.
have [h12|h12] := leP (K%:R - 12%:R) hi.
- (* near the right wall: move by K - 27 *)
  have [a [b ab]] := shift_ex K26; have eab : a%:R + 27%:R = b%:R + K%:R :> R by rewrite -!natrD ab.
  exists a, b; split => [x /andP[x1 x2]|x i /andP[x1 x2] /andP[c1 c2]|I /andP[c1 c2]].
  + by apply/andP; split; lra.
  + by apply: right_cell => //; [rewrite -ltnS -(ltr_nat R) -natr1 natrM; lra | rewrite -(ltr_nat R) natrM; lra].
  + by apply: right_line => //; [rewrite -ltnS -(ltr_nat R) -natr1; lra | rewrite -(ltr_nat R); lra].
(* in the middle: move the left end into [12, 13) *)
have [f /andP[f1 f2]] := nat_floor (ltW lo0).
have f12 : (12 <= f)%nat by rewrite -ltnS -(ltr_nat R) -natr1; lra.
have ef : (f - 12)%:R = f%:R - 12%:R :> R by rewrite natrB.
have eK : (K - 12)%:R = K%:R - 12%:R :> R by rewrite natrB // (leq_trans _ K26).
exists (f - 12)%nat, 0%nat; rewrite ef; split => [x /andP[x1 x2]|x i /andP[x1 x2] /andP[c1 c2]|I /andP[c1 c2]].
+ by apply/andP; split; lra.
+ apply: mid_cell => //.
  * by rewrite -ltnS -(ltr_nat R) -natr1 natrM; lra.
  * by rewrite -(ltr_nat R) natrM; lra.
  * by rewrite -(ltr_nat R) natrD !natrM ef eK; lra.
+ apply: mid_line => //.
  * by rewrite -(ler_nat R); lra.
  * by rewrite -(ltr_nat R); lra.
  * by rewrite -(ltr_nat R) !natrD ef; lra.
Qed.
End Window.
