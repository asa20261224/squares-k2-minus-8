(* Board.v -- measures made of uniform cells and uniform pieces of integer lines. *)
From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From mathcomp Require Import ring lra.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Require Import Packing Grid.

Section Board.
Variable R : realType.
Local Notation MR := (measurableTypeR R).
Local Notation plane := (MR * MR)%type.
Local Notation leb := (@lebesgue_measure R).
Definition h : R := 12%:R^-1.

(* the basic piece [0,1/12) and the basic cell [0,1/12)^2 with Lebesgue measure *)
Definition seg : set MR := `[0, h[.
Lemma mseg : measurable seg. Proof. exact: measurable_itv. Qed.
Definition seg0 : {measure set MR -> \bar R} := [the measure _ _ of mrestr leb mseg].
Definition cell0 : {measure set plane -> \bar R} := [the measure _ _ of mrestr (leb \x leb)%E (measurableM mseg mseg)].

(* the same moved to the cell (i,j) of the grid of side 1/12, to the piece j of the line x = I, and to the piece j of the line y = I *)
Definition mv_cell (i j : nat) (p : plane) : plane := (p.1 + i%:R * h, p.2 + j%:R * h).
Definition mv_v (I j : nat) (y : MR) : plane := (I%:R, y + j%:R * h).
Definition mv_h (I j : nat) (x : MR) : plane := (x + j%:R * h, I%:R).
Lemma m_cell i j : measurable_fun setT (mv_cell i j).
Proof. by apply/prod_measurable_funP; split; apply: measurable_funD. Qed.
Lemma m_v I j : measurable_fun setT (mv_v I j).
Proof. by apply/prod_measurable_funP; split; [exact: measurable_cst | apply: measurable_funD]. Qed.
Lemma m_h I j : measurable_fun setT (mv_h I j).
Proof. by apply/prod_measurable_funP; split; [apply: measurable_funD | exact: measurable_cst]. Qed.
Definition cell i j : {measure set plane -> \bar R} := [the measure _ _ of pushforward cell0 (m_cell i j)].
Definition vpiece I j : {measure set plane -> \bar R} := [the measure _ _ of pushforward seg0 (m_v I j)].
Definition hpiece I j : {measure set plane -> \bar R} := [the measure _ _ of pushforward seg0 (m_h I j)].

Lemma leb_seg : leb seg = h%:E.
Proof. by rewrite /seg lebesgue_measure_itv /= lte_fin /h invr_gt0 ltr0n /= oppr0 adde0. Qed.
Lemma cellT i j : cell i j setT = (h * h)%:E.
Proof. by rewrite /cell /= /pushforward /cell0 /= /mrestr preimage_setT setTI product_measure1E //= ?leb_seg //; exact: mseg. Qed.
Lemma vT I j : vpiece I j setT = h%:E.
Proof. by rewrite /vpiece /= /pushforward /seg0 /= /mrestr preimage_setT setTI leb_seg. Qed.
Lemma hT I j : hpiece I j setT = h%:E.
Proof. by rewrite /hpiece /= /pushforward /seg0 /= /mrestr preimage_setT setTI leb_seg. Qed.
End Board.
