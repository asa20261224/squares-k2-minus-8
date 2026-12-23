(* Packing.v -- unit squares, packings, and the covering argument (Lemma 1), for an arbitrary measure on the plane. *)
From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From mathcomp Require Import ring lra.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Packing.
Variable R : realType.
Local Notation plane := (measurableTypeR R * measurableTypeR R)%type.

(* A unit square: centre (cx, cy) and direction (co, si), a unit vector. *)
Record usq := USq { cx : R; cy : R; co : R; si : R; unit_dir : co ^+ 2 + si ^+ 2 = 1 }.
Definition along (q : usq) (p : plane) : R := (p.1 - cx q) * co q + (p.2 - cy q) * si q.
Definition across (q : usq) (p : plane) : R := (p.2 - cy q) * co q - (p.1 - cx q) * si q.
Definition closed_sq (q : usq) : set plane := [set p | `|along q p| <= 2^-1 /\ `|across q p| <= 2^-1].
Definition open_sq (q : usq) : set plane := [set p | `|along q p| < 2^-1 /\ `|across q p| < 2^-1].
Definition box (L : R) : set plane := [set p | (0 <= p.1 <= L) /\ (0 <= p.2 <= L)].
Definition obox (L : R) : set plane := [set p | (0 < p.1 < L) /\ (0 < p.2 < L)].

(* n unit squares with pairwise disjoint interiors in [0,L]^2 *)
Definition packable (n : nat) (L : R) : Prop :=
  exists s : 'I_n -> usq, (forall i, closed_sq (s i) `<=` box L) /\ (forall i j, i != j -> open_sq (s i) `&` open_sq (s j) = set0).
(* s(n) = L *)
Definition optimal (n : nat) (L : R) : Prop := packable n L /\ forall L', packable n L' -> L <= L'.

Lemma open_closed q : open_sq q `<=` closed_sq q.
Proof. by move=> p [h1 h2]; split; exact: ltW. Qed.

(* enlarge about the origin by l and move by (t,t); the unit square with the same direction around the new centre *)
Definition spread (l t : R) (q : usq) : usq := USq (l * cx q + t) (l * cy q + t) (unit_dir q).

Lemma spread_open (l t : R) q p : 1 < l -> closed_sq (spread l t q) p -> open_sq q ((p.1 - t) / l, (p.2 - t) / l).
Proof.
move=> l1 [h1 h2]; have l0 : 0 < l by lra.
have e1 : along q ((p.1 - t) / l, (p.2 - t) / l) = along (spread l t q) p / l.
  by rewrite /along /=; field; rewrite gt_eqF.
have e2 : across q ((p.1 - t) / l, (p.2 - t) / l) = across (spread l t q) p / l.
  by rewrite /across /=; field; rewrite gt_eqF.
split; rewrite ?e1 ?e2 normrM normfV (gtr0_norm l0) ltr_pdivrMr //.
  by apply: (le_lt_trans h1); rewrite ltr_pMr // invr_gt0.
by apply: (le_lt_trans h2); rewrite ltr_pMr // invr_gt0.
Qed.

Lemma measurable_along q : measurable_fun setT (along q).
Proof.
by apply: measurable_funD; apply: measurable_funM => //; apply: measurable_funB. Qed.
Lemma measurable_across q : measurable_fun setT (across q).
Proof.
by apply: measurable_funB; apply: measurable_funM => //; apply: measurable_funB. Qed.
Lemma measurable_closed_sq q : measurable (closed_sq q).
Proof.
have -> : closed_sq q = (along q @^-1` `[- 2^-1, 2^-1]) `&` (across q @^-1` `[- 2^-1, 2^-1]).
  apply/seteqP; split=> p; rewrite /closed_sq /= !in_itv /= -!ler_norml //.
apply: measurableI; rewrite -[X in measurable X]setTI.
  by apply: measurable_along => //; exact: measurable_itv.
by apply: measurable_across => //; exact: measurable_itv.
Qed.

(* Lemma 1: a measure that gives every closed unit square in the open container (0,K)^2 at least 1, and the container less than n,
   shows that n unit squares do not fit into a square of side less than K. *)
Lemma measurable_obox K : measurable (obox K).
Proof.
have -> : obox K = (fst @^-1` `]0, K[) `&` (snd @^-1` `]0, K[).
  by apply/seteqP; split=> p; rewrite /obox /= !in_itv.
by apply: measurableI; rewrite -[X in measurable X]setTI; [exact: measurable_fst | exact: measurable_snd].
Qed.

Theorem cover_lower_bound (mu : {measure set plane -> \bar R}) (K : R) (n : nat) (L : R) :
  (forall q, closed_sq q `<=` obox K -> (1 <= mu (closed_sq q))%E) -> (mu (obox K) < n%:R%:E)%E ->
  packable n L -> K <= L.
Proof.
move=> cov small [s [ins dis]]; rewrite leNgt; apply/negP => LK.
have n0 : (0 < n)%N.
  by rewrite lt0n; apply/eqP => n0; move: small; rewrite n0 ltNge measure_ge0.
(* the side of the smaller square is not negative, because it contains a point *)
have L0 : 0 <= L.
  have /(ins (Ordinal n0)) [/andP[a b] _] : closed_sq (s (Ordinal n0)) (cx (s (Ordinal n0)), cy (s (Ordinal n0))).
    by rewrite /closed_sq /along /across /= !subrr !mul0r addr0 subr0 normr0 invr_ge0.
  exact: le_trans a b.
have K0 : 0 < K by lra.
(* factor and shift *)
pose l : R := if L == 0 then 2 else (1 + K / L) / 2.
have [l1 lL] : 1 < l /\ l * L < K.
  rewrite /l; case: eqP => [->|/eqP Ln0]; first by split; lra.
  have Lp : 0 < L by rewrite lt_neqAle eq_sym Ln0.
  have : 1 < K / L by rewrite ltr_pdivlMr // mul1r.
  move=> h; split; first by lra.
  have -> : (1 + K / L) / 2 * L = (L + K) / 2 by field.
  lra.
pose t : R := (K - l * L) / 2.
have t0 : 0 < t by rewrite /t; lra.
have l0 : 0 < l by lra.
pose q i := spread l t (s i).
have qin i : closed_sq (q i) `<=` obox K.
  move=> p /(spread_open l1) /open_closed /(ins i) [/= /andP[a b] /andP[c d]].
  have back (x : R) : 0 <= (x - t) / l -> (x - t) / l <= L -> 0 < x < K.
    rewrite pmulr_lge0 ?invr_gt0 // ler_pdivrMr // => h1 h2; apply/andP; split; first by lra.
    by rewrite /t in h1 h2 *; rewrite (mulrC L l) in h2; lra.
  by split; apply: back.
(* the closed squares as a sequence, empty from the n-th on *)
pose Fs (m : nat) : set plane := if insub m is Some i then closed_sq (q (i : 'I_n)) else set0.
have FsE (i : 'I_n) : Fs i = closed_sq (q i) by rewrite /Fs valK.
have mFs m : measurable (Fs m) by rewrite /Fs; case: insub => [i|] //; exact: measurable_closed_sq.
have tFs : trivIset setT Fs.
  apply/trivIsetP => i j _ _ ij; rewrite /Fs.
  case: insubP => [i' _ ei|_]; last by rewrite set0I.
  case: insubP => [j' _ ej|_]; last by rewrite setI0.
  have ij' : i' != j' by apply: contra ij => /eqP e; rewrite -ei -ej e.
  apply/seteqP; split => // p [hi hj].
  have := dis i' j' ij'; move/seteqP => [H _]; apply: (H ((p.1 - t) / l, (p.2 - t) / l)).
  by split; exact: spread_open.
have big : (n%:R%:E <= mu (\big[setU/set0]_(i < n) Fs i))%E.
  rewrite (measure_bigsetU mu mFs tFs).
  rewrite -[X in X%:R%:E]card_ord -sumr_const -sumEFin; apply: lee_sum => i _.
  by rewrite FsE; apply: cov.
have sub : \big[setU/set0]_(i < n) Fs i `<=` obox K.
  move=> p; rewrite -bigcup_mkord => -[m /= mn].
  by rewrite -[m]/(nat_of_ord (Ordinal mn)) FsE; exact: qin.
have hh : (mu (\big[setU/set0]_(i < n) Fs i) <= mu (obox K))%E.
  apply: le_measure => //; rewrite inE; last exact: measurable_obox.
  by apply: bigsetU_measurable => i _; exact: mFs.
by have := le_lt_trans (le_trans big hh) small; rewrite ltxx.
Qed.

End Packing.
