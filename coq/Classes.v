(* Classes.v -- the pattern that serves every side K >= 26: classes of cells and lines, and how a window of the container of side K fits into side 27. *)
From mathcomp Require Import all_ssreflect zify.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.

(* the class of the cell with index i (cells of side 1/12) in a container of side K: distance class of its unit block (at most 12) and offset
   inside the block, counted from the nearer wall; blocks of class 12 are mirror symmetric, so that their offset is folded *)
Definition cl (K i : nat) : nat * nat :=
  let a := i %/ 12 in let u := i %% 12 in let b := K - a.+1 in
  if (12 <= a) && (12 <= b) then (12, minn u (11 - u)) else if a <= b then (a, u) else (b, 11 - u).
(* the class of the line x = I *)
Definition li (K I : nat) : nat := minn (minn I (K - I)) 12.

(* near the left wall *)
Lemma cl_left K i : 26 <= K -> i < 14 * 12 -> cl 27 i = cl K i.
Proof.
move=> K26 i14; rewrite /cl; have a14 : i %/ 12 < 14 by rewrite ltn_divLR.
have h1 : (12 <= 27 - (i %/ 12).+1) by lia. have h2 : (12 <= K - (i %/ 12).+1) by lia.
rewrite h1 h2 !andbT; case: ifP => // /negbT; rewrite -ltnNge => a12.
by rewrite !ifT //; lia.
Qed.
Lemma li_left K I : 26 <= K -> I < 14 -> li 27 I = li K I.
Proof. by move=> K26 I14; rewrite /li; lia. Qed.
(* near the right wall: the blocks a of side 27 and a + K - 27 of side K have the same distance from the wall *)
Lemma cl_right K i j : 26 <= K -> 13 * 12 <= i -> i < 27 * 12 -> i + 12 * K = j + 12 * 27 -> cl 27 i = cl K j.
Proof.
move=> K26 i13 i27 E.
have [a [u [ei u12]]] : exists a u, i = a * 12 + u /\ u < 12 by exists (i %/ 12), (i %% 12); rewrite -divn_eq ltn_mod.
have ej : j = (a + K - 27) * 12 + u by lia.
have a13 : 13 <= a by lia. have a27 : a < 27 by lia.
rewrite /cl ei ej !divnMDl // !modnMDl (divn_small u12) (modn_small u12) !addn0.
have -> : K - (a + K - 27).+1 = 27 - a.+1 by lia.
have -> : (12 <= a) by lia. have -> : (12 <= a + K - 27) by lia.
case: ifP => // /negbT; rewrite -ltnNge => b12.
by rewrite !ifF //; lia.
Qed.
Lemma li_right K I J : 26 <= K -> 14 <= I -> I < 27 -> I + K = J + 27 -> li 27 I = li K J.
Proof. by move=> K26 I14 I27 E; rewrite /li; lia. Qed.
(* in the middle everything has class 12 *)
Lemma cl_mid K i j u : 12 * 12 <= i -> i < 15 * 12 -> 12 * 12 <= j -> j < (K - 12) * 12 -> i %% 12 = u -> j %% 12 = u -> cl 27 i = cl K j.
Proof.
move=> i12 i15 j12 jK <- e; rewrite /cl e.
have a1 : 12 <= i %/ 12 by rewrite leq_divRL. have a2 : i %/ 12 < 15 by rewrite ltn_divLR.
have b1 : 12 <= j %/ 12 by rewrite leq_divRL. have b2 : j %/ 12 < K - 12 by rewrite ltn_divLR.
by rewrite a1 b1 !ifT //; lia.
Qed.
Lemma li_mid K I J : 12 <= I -> I <= 15 -> 12 <= J -> J + 12 <= K -> li 27 I = li K J.
Proof. by move=> *; rewrite /li; lia. Qed.

(* the same facts in the form needed for a move by a - b units: index i of side 27 corresponds to index j of side K *)
Definition cell_ok K a b i := exists j, [/\ i + 12 * a = j + 12 * b, j < 12 * K & cl 27 i = cl K j].
Definition line_ok K a b I := exists J, [/\ I + a = J + b, J < K & li 27 I = li K J].
Lemma left_cell K i : 26 <= K -> i < 14 * 12 -> cell_ok K 0 0 i.
Proof. by move=> K26 i14; exists i; split; [| lia | exact: cl_left]. Qed.
Lemma left_line K I : 26 <= K -> I < 14 -> line_ok K 0 0 I.
Proof. by move=> K26 i14; exists I; split; [| lia | exact: li_left]. Qed.
Lemma right_cell K a b i : 26 <= K -> a + 27 = b + K -> 13 * 12 <= i -> i < 27 * 12 -> cell_ok K a b i.
Proof. by move=> K26 ab i13 i27; exists (i + 12 * K - 12 * 27); split; [lia | lia | apply: cl_right => //; lia]. Qed.
Lemma right_line K a b I : 26 <= K -> a + 27 = b + K -> 14 <= I -> I < 27 -> line_ok K a b I.
Proof. by move=> K26 ab i13 i27; exists (I + K - 27); split; [lia | lia | apply: li_right => //; lia]. Qed.
Lemma mid_cell K f i : 12 <= f -> 12 * 12 <= i -> i < 15 * 12 -> i + 12 * (f - 12) < (K - 12) * 12 -> cell_ok K (f - 12) 0 i.
Proof.
move=> f12 i1 i2 j2; exists (i + 12 * (f - 12)); split; [lia | lia | apply: (cl_mid i1 i2 _ j2 erefl); [lia |]].
by rewrite addnC mulnC modnMDl.
Qed.
Lemma mid_line K f I : 12 <= f -> 12 <= I -> I < 15 -> I + (f - 12) + 12 < K -> line_ok K (f - 12) 0 I.
Proof. by move=> f12 i1 i2 j2; exists (I + (f - 12)); split; [lia | lia | apply: li_mid; lia]. Qed.
Lemma shift_ex K : 26 <= K -> exists a b, a + 27 = b + K.
Proof. by move=> K26; case: (leqP 27 K) => k27; [exists (K - 27), 0 | exists 0, (27 - K)]; lia. Qed.
