(* Family.v -- the reference side 27 suffices for every side K >= 26. *)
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
Require Import Packing Grid Board Finite Classes Window Transfer.

Section Family.
Variable R : realType.
Local Notation MR := (measurableTypeR R).
Local Notation plane := (MR * MR)%type.
Local Notation usq := (usq R).

(* the bounding box of a unit square: half-width (|co| + |si|)/2 *)
Definition hw (q : usq) : R := (`|co q| + `|si q|) / 2%:R.
Lemma hw_ge0 q : 0 <= hw q. Proof. by rewrite divr_ge0 // addr_ge0. Qed.
Lemma hw_le q : hw q <= 3%:R / 4%:R.
Proof.
have := unit_dir q; rewrite -(real_normK (num_real (co q))) -(real_normK (num_real (si q))) /hw.
move: (`|co q|) (`|si q|) (normr_ge0 (co q)) (normr_ge0 (si q)) => a b a0 b0 e.
by have := sqr_ge0 (a - b); nra.
Qed.
(* rotation by (c,s) and back *)
Lemma rot1 (x y c s : R) : c ^+ 2 + s ^+ 2 = 1 -> x = (x * c + y * s) * c - (y * c - x * s) * s.
Proof. by move=> e; rewrite -[LHS]mulr1 -e; ring. Qed.
Lemma rot2 (x y c s : R) : c ^+ 2 + s ^+ 2 = 1 -> y = (x * c + y * s) * s + (y * c - x * s) * c.
Proof. by move=> e; rewrite -[LHS]mulr1 -e; ring. Qed.
Lemma extent q p : closed_sq q p -> cx q - hw q <= p.1 <= cx q + hw q /\ cy q - hw q <= p.2 <= cy q + hw q.
Proof.
move=> [h1 h2]; have e := unit_dir q.
have ex : p.1 - cx q = along q p * co q - across q p * si q :> R by exact: rot1.
have ey : p.2 - cy q = along q p * si q + across q p * co q :> R by exact: rot2.
have bnd (u v s t : R) : `|u| <= 2^-1 -> `|v| <= 2^-1 -> `|u * s| + `|v * t| <= (`|s| + `|t|) / 2%:R.
  move=> u1 v1; rewrite !normrM mulrDl; apply: lerD; rewrite [leRHS]mulrC; exact: ler_wpM2r.
split; rewrite -ler_distl.
  by rewrite ex; apply: (le_trans (ler_normB _ _)); exact: bnd.
by rewrite ey /hw addrC; apply: (le_trans (ler_normD _ _)); rewrite addrC [X in _ <= X / _]addrC; exact: bnd.
Qed.
Definition at_ (q : usq) (u v : R) : plane := (cx q + u * co q - v * si q, cy q + u * si q + v * co q).
Lemma at_in q u v : `|u| <= 2^-1 -> `|v| <= 2^-1 -> closed_sq q (at_ q u v).
Proof.
move=> h1 h2; have e := unit_dir q; rewrite /closed_sq /=.
have r1 (x y a b c s : R) : c ^+ 2 + s ^+ 2 = 1 -> (x + a * c - b * s - x) * c + (y + a * s + b * c - y) * s = a.
  by move=> e'; rewrite -[RHS]mulr1 -e'; ring.
have r2 (x y a b c s : R) : c ^+ 2 + s ^+ 2 = 1 -> (y + a * s + b * c - y) * c - (x + a * c - b * s - x) * s = b.
  by move=> e'; rewrite -[RHS]mulr1 -e'; ring.
have -> : along q (at_ q u v) = u by exact: r1.
by have -> : across q (at_ q u v) = v by exact: r2.
Qed.
Lemma sg_half (x : R) : `|Num.sg x / 2%:R| <= 2^-1.
Proof.
have h0 : 0 <= 2^-1 :> R by rewrite invr_ge0.
by case: sgrP => _; rewrite ?mul0r ?normr0 ?mul1r ?mulN1r ?normrN // ger0_norm.
Qed.
Lemma extremes q (K : R) : closed_sq q `<=` obox K ->
  [/\ 0 < cx q - hw q, cx q + hw q < K, 0 < cy q - hw q & cy q + hw q < K].
Proof.
move=> ins; have s1 := sg_half (co q); have s2 := sg_half (si q).
have n1 : `|- (Num.sg (co q) / 2%:R)| <= 2^-1 by rewrite normrN. have n2 : `|- (Num.sg (si q) / 2%:R)| <= 2^-1 by rewrite normrN.
have key (x a b c d : R) : c = `|a| -> d = `|b| -> x + (- (Num.sg a / 2%:R)) * a - Num.sg b / 2%:R * b = x - (c + d) / 2%:R.
  by move=> -> ->; rewrite (normrEsg a) (normrEsg b); move: (Num.sg a) (Num.sg b) => g g1; field.
have key2 (x a b c d : R) : c = `|a| -> d = `|b| -> x + Num.sg a / 2%:R * a - (- (Num.sg b / 2%:R)) * b = x + (c + d) / 2%:R.
  by move=> -> ->; rewrite (normrEsg a) (normrEsg b); move: (Num.sg a) (Num.sg b) => g g1; field.
have key3 (x a b c d : R) : c = `|a| -> d = `|b| -> x + (- (Num.sg b / 2%:R)) * b + (- (Num.sg a / 2%:R)) * a = x - (c + d) / 2%:R.
  by move=> -> ->; rewrite (normrEsg a) (normrEsg b); move: (Num.sg a) (Num.sg b) => g g1; field.
have key4 (x a b c d : R) : c = `|a| -> d = `|b| -> x + Num.sg b / 2%:R * b + Num.sg a / 2%:R * a = x + (c + d) / 2%:R.
  by move=> -> ->; rewrite (normrEsg a) (normrEsg b); move: (Num.sg a) (Num.sg b) => g g1; field.
split.
- by have [/andP[+ _] _] := ins _ (at_in q n1 s2); rewrite /at_ /= (key _ _ _ _ _ erefl erefl).
- by have [/andP[_ +] _] := ins _ (at_in q s1 n2); rewrite /at_ /= (key2 _ _ _ _ _ erefl erefl).
- by have [_ /andP[+ _]] := ins _ (at_in q n2 n1); rewrite /at_ /= (key3 _ _ _ _ _ erefl erefl).
- by have [_ /andP[_ +]] := ins _ (at_in q s2 s1); rewrite /at_ /= (key4 _ _ _ _ _ erefl erefl).
Qed.

(* a cell or a line piece that has positive measure in B contains a point of B *)
Lemma cell_point i j (B : set plane) : cell R i j B != 0%E -> exists y : plane, [/\ @seg R y.1, @seg R y.2 & B (mv_cell i j y)].
Proof.
move=> nz; have [E|/set0P[y [By [y1 y2]]]] := eqVneq (@mv_cell R i j @^-1` B `&` (@seg R `*` @seg R)) set0; last by exists y.
by move: nz; rewrite /cell /= /pushforward /= /cell0 /= /mrestr E measure0 eqxx.
Qed.
Lemma vpiece_point I j (B : set plane) : vpiece R I j B != 0%E -> exists y : MR, @seg R y /\ B (mv_v I j y).
Proof.
move=> nz; have [E|/set0P[y [By y1]]] := eqVneq (@mv_v R I j @^-1` B `&` @seg R) set0; last by exists y.
by move: nz; rewrite /vpiece /= /pushforward /= /seg0 /= /mrestr E measure0 eqxx.
Qed.
Lemma hpiece_point I j (B : set plane) : hpiece R I j B != 0%E -> exists y : MR, @seg R y /\ B (mv_h I j y).
Proof.
move=> nz; have [E|/set0P[y [By y1]]] := eqVneq (@mv_h R I j @^-1` B `&` @seg R) set0; last by exists y.
by move: nz; rewrite /hpiece /= /pushforward /= /seg0 /= /mrestr E measure0 eqxx.
Qed.
Lemma h12 : 12%:R * h R = 1. Proof. by rewrite /h mulfV // pnatr_eq0. Qed.
Lemma seg_cell (y : R) i : @seg R y -> in_cell (y + i%:R * h R) i.
Proof.
rewrite /seg /= in_itv /= => /andP[y0 y1]; rewrite /in_cell mulrDr mulrCA h12 mulr1.
have : 12%:R * y < 12%:R * h R by rewrite ltr_pM2l // ltr0n.
have : 0 <= 12%:R * y by rewrite mulr_ge0 // ler0n.
by rewrite h12 => ? ?; apply/andP; split; lra.
Qed.
Lemma shift_index (i j a b : nat) : (i + 12 * a = j + 12 * b)%nat -> i%:R * h R - b%:R + a%:R = j%:R * h R.
Proof.
move=> e0; have : (i + 12 * a)%:R * h R = (j + 12 * b)%:R * h R by rewrite e0.
rewrite (natrD _ i) (natrD _ j).
rewrite (natrM _ 12 a) (natrM _ 12 b) (mulrDl (i%:R)) (mulrDl (j%:R)).
have E (z : R) : 12%:R * z * h R = z by rewrite mulrAC h12 mul1r.
rewrite !E.
by move: (i%:R * h R) (j%:R * h R) (a%:R : R) (b%:R : R) => x y u v e; lra.
Qed.

(* the board of side K made from two tables of densities by class *)
Variables (A : nat * nat -> nat * nat -> N) (L : nat -> nat * nat -> N).
Definition WK K i j := A (cl K i) (cl K j).
Definition TK K I j := L (li K I) (cl K j).
Definition bd K := board R (12 * K) K (WK K) (TK K).

(* the unit square moved by (s1, s2) *)
Definition moved (q : usq) (s1 s2 : R) : usq := USq (cx q + s1) (cy q + s2) (unit_dir q).
Lemma moved_in q s1 s2 (x y : R) : closed_sq (moved q s1 s2) (x, y) = closed_sq q (x - s1, y - s2).
Proof.
have e1 (z c s : R) : z - (c + s) = z - s - c by ring.
by rewrite /closed_sq /along /across /= !e1.
Qed.

Lemma num_ge0E (z : N) (a : \bar R) : (0 <= a -> 0 <= (nn R z)%:num%:E * a)%E.
Proof. by move=> a0; apply: mule_ge0. Qed.

Lemma le_by_eq (a b a' b' : \bar R) : a = a' -> b = b' -> (a' <= b')%E -> (a <= b)%E.
Proof. by move=> -> ->. Qed.

(* the reference side is written as a variable that equals 27, so that Coq does not expand sums with 27 * 12 terms *)
Theorem transfer (K0 K : nat) q : K0 = 27%nat -> (26 <= K)%nat -> closed_sq q `<=` obox K%:R ->
  exists q', closed_sq q' `<=` obox K0%:R /\ (bd K0 (closed_sq q') <= bd K (closed_sq q))%E.
Proof.
move=> K0E K26 ins; have [x1 x2 y1 y2] := extremes ins; have w0 := hw_ge0 q; have w1 := hw_le q.
have ord (z : R) : z - hw q <= z + hw q by lra.
have len (z : R) : z + hw q - (z - hw q) <= 3%:R / 2%:R by lra.
have [a1 [b1 [X1 X2 X3]]] := window K26 x1 x2 (ord _) (len _).
have [a2 [b2 [Y1 Y2 Y3]]] := window K26 y1 y2 (ord _) (len _).
pose q' := moved q (b1%:R - a1%:R) (b2%:R - a2%:R).
have opp (x a b : R) : x - (b - a) = x - b + a by ring.
have opp' (x a b : R) : x - (b - a) + b - a = x by ring.
(* a point of the moved square, seen in the old one *)
have pt (x y : R) : closed_sq q' (x, y) ->
    (cx q - hw q <= x - (b1%:R - a1%:R) <= cx q + hw q) /\ (cy q - hw q <= y - (b2%:R - a2%:R) <= cy q + hw q).
  by rewrite moved_in => /extent.
exists q'; split.
  rewrite K0E => -[x y] /pt [px py]; split => /=.
    by have := X1 _ px; rewrite opp'.
  by have := Y1 _ py; rewrite opp'.
(* indices of cells and lines that the moved square can meet *)
pose P1 := (fun i => `[< cell_ok K a1 b1 i >]); pose P2 := (fun i => `[< cell_ok K a2 b2 i >]).
pose Q1 := (fun i => `[< line_ok K a1 b1 i >]); pose Q2 := (fun i => `[< line_ok K a2 b2 i >]).
pose f1 i := (i + 12 * a1 - 12 * b1)%nat; pose f2 i := (i + 12 * a2 - 12 * b2)%nat.
pose g1 i := (i + a1 - b1)%nat; pose g2 i := (i + a2 - b2)%nat.
have P1lt i : P1 i -> (f1 i < 12 * K)%nat by move=> /asboolP[j [e l _]]; rewrite /f1 e addnK.
have P2lt i : P2 i -> (f2 i < 12 * K)%nat by move=> /asboolP[j [e l _]]; rewrite /f2 e addnK.
have Q1lt i : Q1 i -> (g1 i < K)%nat by move=> /asboolP[j [e l _]]; rewrite /g1 e addnK.
have Q2lt i : Q2 i -> (g2 i < K)%nat by move=> /asboolP[j [e l _]]; rewrite /g2 e addnK.
have P1inj i j : P1 i -> P1 j -> f1 i = f1 j -> i = j.
  by move=> /asboolP[i' [e _ _]] /asboolP[j' [e' _ _]]; rewrite /f1 e e' !addnK => E; apply/eqP; rewrite -(eqn_add2r (12 * a1)) e e' E.
have P2inj i j : P2 i -> P2 j -> f2 i = f2 j -> i = j.
  by move=> /asboolP[i' [e _ _]] /asboolP[j' [e' _ _]]; rewrite /f2 e e' !addnK => E; apply/eqP; rewrite -(eqn_add2r (12 * a2)) e e' E.
have Q1inj i j : Q1 i -> Q1 j -> g1 i = g1 j -> i = j.
  by move=> /asboolP[i' [e _ _]] /asboolP[j' [e' _ _]]; rewrite /g1 e e' !addnK => E; apply/eqP; rewrite -(eqn_add2r a1) e e' E.
have Q2inj i j : Q2 i -> Q2 j -> g2 i = g2 j -> i = j.
  by move=> /asboolP[i' [e _ _]] /asboolP[j' [e' _ _]]; rewrite /g2 e e' !addnK => E; apply/eqP; rewrite -(eqn_add2r a2) e e' E.
have nz (w a : \bar R) : (w * a != 0 -> a != 0)%E by apply: contraNneq => ->; rewrite mule0.
have E0 := @boardE R (12 * K0) K0 (WK K0) (TK K0) (closed_sq q').
have E1 := @boardE R (12 * K) K (WK K) (TK K) (closed_sq q).
apply: (le_by_eq E0 E1); clear E0 E1; apply: lee_add; [|apply: lee_add].
- (* cells *)
  apply: (@sum_inj2 R _ _ _ _ P1 P2 f1 f2 (fun i j => (nn R (WK K0 i j))%:num%:E * cell R i j (closed_sq q'))%E
    (fun i j => (nn R (WK K i j))%:num%:E * cell R i j (closed_sq q))%E) => //.
  + move=> i j /nz /cell_point[[u v] [/= su sv]]; rewrite /mv_cell /= => /pt [px py]; split; apply/asboolP.
      by apply: (X2 _ _ px); rewrite opp'; exact: seg_cell.
    by apply: (Y2 _ _ py); rewrite opp'; exact: seg_cell.
  + move=> i j /asboolP[i' [ei _ ci]] /asboolP[j' [ej _ cj]]; rewrite /f1 /f2 ei ej !addnK /WK K0E ci cj; congr (_ * _)%E.
    rewrite /cell /= /pushforward; congr (cell0 R _); apply/funext => -[u v]; rewrite /preimage /= /mv_cell /= moved_in !opp.
    have sx := shift_index ei; have sy := shift_index ej; have e3 (x y b a : R) : x + y - b + a = x + (y - b + a) by ring.
    by rewrite !e3 sx sy.
- (* lines x = I *)
  apply: (@sum_inj2 R _ _ _ _ Q1 P2 g1 f2 (fun i j => (nn R (TK K0 i j))%:num%:E * vpiece R i j (closed_sq q'))%E
    (fun i j => (nn R (TK K i j))%:num%:E * vpiece R i j (closed_sq q))%E) => //.
  + move=> i j /nz /vpiece_point[v [sv]]; rewrite /mv_v /= => /pt [px py]; split; apply/asboolP.
      by apply: X3; move: px; rewrite opp addrAC.
    by apply: (Y2 _ _ py); rewrite opp'; exact: seg_cell.
  + move=> i j /asboolP[i' [ei _ ci]] /asboolP[j' [ej _ cj]]; rewrite /g1 /f2 ei ej !addnK /TK K0E ci cj; congr (_ * _)%E.
    rewrite /vpiece /= /pushforward; congr (seg0 R _); apply/funext => v; rewrite /preimage /= /mv_v /= moved_in !opp.
    have sy := shift_index ej; have e3 (x y b a : R) : x + y - b + a = x + (y - b + a) by ring.
    have sx : i%:R - b1%:R + a1%:R = i'%:R :> R by have := congr1 (fun m : nat => m%:R : R) ei; rewrite !natrD => E; lra.
    by rewrite !e3 sx sy.
- (* lines y = I *)
  apply: (@sum_inj2 R _ _ _ _ Q2 P1 g2 f1 (fun i j => (nn R (TK K0 i j))%:num%:E * hpiece R i j (closed_sq q'))%E
    (fun i j => (nn R (TK K i j))%:num%:E * hpiece R i j (closed_sq q))%E) => //.
  + move=> i j /nz /hpiece_point[v [sv]]; rewrite /mv_h /= => /pt [px py]; split; apply/asboolP.
      by apply: Y3; move: py; rewrite opp addrAC.
    by apply: (X2 _ _ px); rewrite opp'; exact: seg_cell.
  + move=> i j /asboolP[i' [ei _ ci]] /asboolP[j' [ej _ cj]]; rewrite /g2 /f1 ei ej !addnK /TK K0E ci cj; congr (_ * _)%E.
    rewrite /hpiece /= /pushforward; congr (seg0 R _); apply/funext => v; rewrite /preimage /= /mv_h /= moved_in !opp.
    have sx := shift_index ej; have e3 (x y b a : R) : x + y - b + a = x + (y - b + a) by ring.
    have sy : i%:R - b2%:R + a2%:R = i'%:R :> R by have := congr1 (fun m : nat => m%:R : R) ei; rewrite !natrD => E; lra.
    by rewrite !e3 sx sy.
Qed.
End Family.
