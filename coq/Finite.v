(* Finite.v -- a board: finitely many uniform cells and line pieces with weights from a table of natural numbers; its total mass by computation. *)
From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From mathcomp Require Import ring lra.
From Coq Require Import NArith.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Require Import SumN Packing Grid Board.


Section Finite.
Variable R : realType.
Local Notation MR := (measurableTypeR R).
Local Notation plane := (MR * MR)%type.
(* the real number of a table entry; locked, because entries are far too large for unary numbers *)
Fact r_key : unit. Proof. by []. Qed.
Definition r : N -> R := locked_with r_key (fun z => (N.to_nat z)%:R).
Lemma rE z : r z = (N.to_nat z)%:R. Proof. by rewrite /r unlock. Qed.
Lemma r_add a b : r (N.add a b) = r a + r b.
Proof. by rewrite !rE Nnat.N2Nat.inj_add -natrD. Qed.
Lemma r_mul a b : r (N.mul a b) = r a * r b.
Proof. by rewrite !rE Nnat.N2Nat.inj_mul -natrM. Qed.
Lemma r_ge0 a : 0 <= r a. Proof. rewrite rE; exact: ler0n. Qed.
Lemma r_lt a b : N.ltb a b = true -> r a < r b.
Proof. by move/N.ltb_lt => H; rewrite !rE ltr_nat; apply/ssrnat.ltP; move: H; rewrite /N.lt Nnat.N2Nat.inj_compare => /PeanoNat.Nat.compare_lt_iff. Qed.
Lemma r_sum f n : r (sumN f n) = \sum_(i < n) r (f i).
Proof. by elim: n => [|n IH]; rewrite ?big_ord0 ?rE // big_ord_recr /= -!rE r_add IH. Qed.
Lemma r_nat n : r (N.of_nat n) = n%:R. Proof. by rewrite !rE Nnat.Nat2N.id. Qed.

(* weights are in units of 2^-32 *)
Definition two32 : N := (2 ^ 32)%num.
Lemma r0 : r N0 = 0. Proof. by rewrite rE. Qed.
Lemma two32_gt0 : 0 < r two32. Proof. by rewrite -r0; exact: r_lt. Qed.
Definition nn (z : N) : {nonneg R} := NngNum (divr_ge0 (r_ge0 z) (ltW two32_gt0)).

(* W i j: density of the cell (i,j) of side 1/12; T I j: density of the piece j of the lines x = I and y = I *)
Definition cells (n : nat) (W : nat -> nat -> N) : {measure set plane -> \bar R} :=
  [the measure _ _ of msum (fun i => [the measure _ _ of msum (fun j => [the measure _ _ of mscale (nn (W i j)) (cell R i j)]) n]) n].
Definition vlines (n k : nat) (T : nat -> nat -> N) : {measure set plane -> \bar R} :=
  [the measure _ _ of msum (fun I => [the measure _ _ of msum (fun j => [the measure _ _ of mscale (nn (T I j)) (vpiece R I j)]) n]) k].
Definition hlines (n k : nat) (T : nat -> nat -> N) : {measure set plane -> \bar R} :=
  [the measure _ _ of msum (fun I => [the measure _ _ of msum (fun j => [the measure _ _ of mscale (nn (T I j)) (hpiece R I j)]) n]) k].
Definition board (n k : nat) W T : {measure set plane -> \bar R} :=
  [the measure _ _ of measure_add (cells n W) ([the measure _ _ of measure_add (vlines n k T) (hlines n k T)])].

Lemma boardE n k W T A : board n k W T A =
  (\sum_(i < n) \sum_(j < n) (nn (W i j))%:num%:E * cell R i j A +
   (\sum_(I < k) \sum_(j < n) (nn (T I j))%:num%:E * vpiece R I j A + \sum_(I < k) \sum_(j < n) (nn (T I j))%:num%:E * hpiece R I j A))%E.
Proof.
rewrite /board -[LHS]/(measure_add (cells n W) ([the measure _ _ of measure_add (vlines n k T) (hlines n k T)]) A).
rewrite measure_addE -[X in (_ + X)%E]/(measure_add (vlines n k T) (hlines n k T) A) measure_addE.
by [].
Qed.

(* total mass in units of 1/(144 * 2^32) *)
Definition massN (n k : nat) (W T : nat -> nat -> N) : N :=
  N.add (sumN (fun i => sumN (fun j => W i j) n) n) (N.mul 24 (sumN (fun I => sumN (fun j => T I j) n) k)).

Lemma double_sum (a b : nat) (w : nat -> nat -> N) (c : R) :
  (\sum_(i < a) \sum_(j < b) (nn (w i j))%:num%:E * c%:E = (r (sumN (fun i => sumN (fun j => w i j) b) a) / r two32 * c)%:E)%E.
Proof.
rewrite r_sum; under eq_bigr do under eq_bigr do rewrite -EFinM.
under eq_bigr do rewrite sumEFin; rewrite sumEFin; congr (_%:E).
rewrite !mulr_suml; apply: eq_bigr => i _; rewrite r_sum !mulr_suml.
by apply: eq_bigr => j _.
Qed.

Lemma board_mass n k W T : board n k W T setT = (r (massN n k W T) / r (N.mul 144 two32))%:E.
Proof.
rewrite boardE; under eq_bigr do under eq_bigr do rewrite cellT.
under [X in (_ + (X + _))%E]eq_bigr do under eq_bigr do rewrite vT.
under [X in (_ + (_ + X))%E]eq_bigr do under eq_bigr do rewrite hT.
rewrite !double_sum -!EFinD; congr (_%:E); rewrite /massN r_add !r_mul.
have -> : r 144 = 12%:R * 12%:R by rewrite rE -natrM. have -> : r 24 = 2%:R * 12%:R by rewrite rE -natrM.
have key (a b w t : R) : w != 0 -> t != 0 -> a / w * (t^-1 * t^-1) + (b / w * t^-1 + b / w * t^-1) = (a + 2%:R * t * b) / (t * t * w).
  by move=> w0 t0; field; rewrite w0 t0.
by apply: key; [rewrite gt_eqF // two32_gt0 | rewrite pnatr_eq0].
Qed.

(* a board of small mass that gives every closed unit square at least 1 *)
Theorem board_optimal (n k m : nat) W T : (m <= k * k)%nat ->
  N.ltb (massN n k W T) (N.mul (N.of_nat m) (N.mul 144 two32)) = true ->
  (forall q, closed_sq q `<=` obox k%:R -> (1 <= board n k W T (closed_sq q))%E) -> optimal m (k%:R : R).
Proof.
move=> small mass cov; apply: (cover_optimal small cov).
apply: (@le_lt_trans _ _ (board n k W T setT)).
  by apply: le_measure => //; rewrite inE; [exact: measurable_obox | exact: measurableT].
rewrite board_mass lte_fin; move/r_lt: mass; rewrite r_mul r_nat ltr_pdivrMr //.
by rewrite r_mul mulr_gt0 ?two32_gt0 // -r0; exact: r_lt.
Qed.
End Finite.
