(* Grid.v -- the k x k grid as a packing; lower bound and grid together. *)
From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From mathcomp Require Import ring lra.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Require Import Packing.
Section Grid.
Variable R : realType.
Local Notation plane := (measurableTypeR R * measurableTypeR R)%type.
(* the grid: k^2 unit squares, hence every smaller number, fit into the side k *)
Local Notation usq := (usq R).
Lemma unit10 : (1 : R) ^+ 2 + 0 ^+ 2 = 1. Proof. by rewrite expr1n expr0n addr0. Qed.
Definition grid_sq (a b : nat) : usq := USq (a%:R + 2^-1) (b%:R + 2^-1) unit10.
Lemma closed_grid a b p : closed_sq (grid_sq a b) p -> a%:R <= p.1 <= a%:R + 1 /\ b%:R <= p.2 <= b%:R + 1.
Proof.
rewrite /closed_sq /along /across /= !mulr0 !mulr1 addr0 subr0 !ler_norml => -[/andP[h1 h2] /andP[h3 h4]].
by split; apply/andP; split; lra.
Qed.
Lemma open_grid a b p : open_sq (grid_sq a b) p -> a%:R < p.1 < a%:R + 1 /\ b%:R < p.2 < b%:R + 1.
Proof.
rewrite /open_sq /along /across /= !mulr0 !mulr1 addr0 subr0 !ltr_norml => -[/andP[h1 h2] /andP[h3 h4]].
by split; apply/andP; split; lra.
Qed.
Lemma nat_same (a b : nat) (x : R) : a%:R < x < a%:R + 1 -> b%:R < x < b%:R + 1 -> a = b.
Proof.
have le (c d : nat) : c%:R < x -> x < d%:R + 1 -> (c <= d)%N.
  by move=> h1 h2; have := lt_trans h1 h2; rewrite natr1 ltr_nat ltnS.
by move=> /andP[h1 h2] /andP[h3 h4]; apply/eqP; rewrite eqn_leq !le.
Qed.
Lemma packable_grid (k n : nat) : (n <= k * k)%N -> packable n (k%:R : R).
Proof.
move=> nk; case: (posnP n) => [->|n0]; first by exists (fun=> grid_sq 0 0); split; case.
have k0 : (0 < k)%N by rewrite lt0n; apply/eqP => E; move: nk; rewrite E leqNgt n0.
have bnd (i : 'I_n) : (i %/ k < k)%N /\ (i %% k < k)%N.
  by rewrite ltn_divLR // ltn_mod k0; split => //; exact: leq_trans (ltn_ord i) nk.
exists (fun i => grid_sq (i %/ k) (i %% k)); split => [i p /closed_grid [/andP[a b] /andP[c d]]|i j ij].
  have [h1 h2] := bnd i.
  have up (m : nat) : (m < k)%N -> m%:R + 1 <= k%:R :> R by rewrite natr1 ler_nat.
  split; apply/andP; split.
  - exact: le_trans (ler0n _ _) a.
  - exact: le_trans b (up _ h1).
  - exact: le_trans (ler0n _ _) c.
  - exact: le_trans d (up _ h2).
apply/seteqP; split => // p [/open_grid [a b] /open_grid [c d]].
move/eqP: ij; apply; apply/val_inj => /=.
by rewrite (divn_eq i k) (divn_eq j k) (nat_same a c) (nat_same b d).
Qed.

(* the lower bound and the grid together *)
Corollary cover_optimal (mu : {measure set plane -> \bar R}) (k n : nat) : (n <= k * k)%N ->
  (forall q, closed_sq q `<=` obox k%:R -> (1 <= mu (closed_sq q))%E) -> (mu (obox k%:R) < n%:R%:E)%E -> optimal n (k%:R : R).
Proof. by move=> nk c m; split; [exact: packable_grid | move=> L; exact: cover_lower_bound c m]. Qed.
End Grid.
