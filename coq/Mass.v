(* Mass.v -- the total mass of the pattern as a polynomial in K, from finitely many sums over the tables. *)
From mathcomp Require Import all_ssreflect zify.
From Coq Require Import NArith Lia NArithRing.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Require Import SumN Classes.
Local Open Scope N_scope.

Lemma sumN_ext f g n : (forall i, (i < n)%nat -> f i = g i) -> sumN f n = sumN g n.
Proof. by elim: n => //= n IH H; rewrite IH ?H // => i h; apply: H; exact: leqW. Qed.
Lemma sumN_add f a b : sumN f (a + b)%nat = sumN f a + sumN (fun i => f (a + i)%nat) b.
Proof. by elim: b => [|b IH]; rewrite ?addn0 ?addnS /= ?N.add_0_r // IH N.add_assoc. Qed.
Lemma sumNS f n : sumN f n.+1 = sumN f n + f n. Proof. by []. Qed.
Lemma sumN_lin f g m n : sumN (fun i => 2 * f i + m * g i) n = 2 * sumN f n + m * sumN g n.
Proof. elim: n => [|n IH]; first by rewrite /sumN !N.mul_0_r. rewrite !sumNS IH; ring. Qed.
Lemma sumN_first f n : sumN f n.+1 = f 0%nat + sumN (fun i => f i.+1) n.
Proof. by elim: n => [|n IH]; [rewrite /= N.add_0_r | rewrite -[LHS]/(sumN f n.+1 + f n.+1) IH /= N.add_assoc]. Qed.
Lemma sumN_rev f n : sumN (fun i => f (n - i.+1)%nat) n = sumN f n.
Proof.
elim: n => // n IH; rewrite sumN_first subn1 /= N.add_comm; congr (_ + _); rewrite -IH.
by apply: sumN_ext => i _; rewrite subSS.
Qed.
Lemma sumN_const c n : sumN (fun=> c) n = N.of_nat n * c.
Proof. by elim: n => [|n IH] //; rewrite sumNS IH Nnat.Nat2N.inj_succ N.mul_succ_l. Qed.

(* one coordinate *)
Definition cl0 (i : nat) : nat * nat := (i %/ 12, i %% 12)%nat.
Definition Cs (f : nat * nat -> N) : N := sumN (fun i => f (cl0 i)) 144.
Definition Es (f : nat * nat -> N) : N := sumN (fun u => f (12, minn u (11 - u))%nat) 12.
Lemma cl_first m i : (i < 144)%nat -> cl (m + 24) i = cl0 i.
Proof.
move=> h; rewrite /cl /cl0; have a12 : (i %/ 12 < 12)%nat by rewrite ltn_divLR.
by rewrite (leqNgt 12 (i %/ 12)) a12 /= ifT //; lia.
Qed.
Lemma cl_middle m a u : (a < m)%nat -> (u < 12)%nat -> cl (m + 24) (144 + (12 * a + u)) = (12, minn u (11 - u))%nat.
Proof.
move=> am u12; rewrite /cl; have -> : (144 + (12 * a + u) = (12 + a) * 12 + u)%nat by lia.
by rewrite divnMDl // modnMDl (divn_small u12) (modn_small u12) !addn0 ifT //; lia.
Qed.
Lemma cl_last m i : (i < 144)%nat -> cl (m + 24) (144 + 12 * m + i) = cl0 (144 - i.+1).
Proof.
move=> i144; have [a [u [ei [u12 a12]]]] : exists a u, (i = a * 12 + u /\ u < 12 /\ a < 12)%nat.
  by exists (i %/ 12)%nat, (i %% 12)%nat; rewrite -divn_eq ltn_mod ltn_divLR.
rewrite /cl /cl0; have -> : (144 + 12 * m + i = (12 + m + a) * 12 + u)%nat by lia.
have -> : (144 - i.+1 = (11 - a) * 12 + (11 - u))%nat by lia.
have v12 : (11 - u < 12)%nat by lia.
rewrite !divnMDl // !modnMDl (divn_small u12) (modn_small u12) (divn_small v12) (modn_small v12) !addn0.
have -> : (m + 24 - (12 + m + a).+1 = 11 - a)%nat by lia.
by rewrite ifF ?ifF //; lia.
Qed.
Lemma split3 (F : nat -> N) a b : sumN F (a + b + a) = sumN F a + sumN (fun i => F (a + i)%nat) b + sumN (fun i => F (a + b + i)%nat) a.
Proof. by rewrite (sumN_add _ (a + b) a) (sumN_add _ a b). Qed.
Lemma part1 f m : sumN (fun i => f (cl (m + 24) i)) 144 = Cs f.
Proof. by apply: sumN_ext => i h; rewrite cl_first. Qed.
Lemma part3 f m : sumN (fun i => f (cl (m + 24) (144 + 12 * m + i))) 144 = Cs f.
Proof. by rewrite /Cs -(sumN_rev (fun i => f (cl0 i))); apply: sumN_ext => i h; rewrite cl_last. Qed.
Lemma part2 f m k : (k <= m)%nat -> sumN (fun i => f (cl (m + 24) (144 + i))) (12 * k) = N.of_nat k * Es f.
Proof.
elim: k => [|k IH] km; first by rewrite muln0.
have -> : (12 * k.+1 = 12 * k + 12)%nat by rewrite mulnS addnC.
rewrite sumN_add IH; last exact: ltnW.
have -> : sumN (fun i => f (cl (m + 24) (144 + (12 * k + i)))) 12 = Es f by apply: sumN_ext => i h; rewrite cl_middle.
by rewrite Nnat.Nat2N.inj_succ N.mul_succ_l.
Qed.
Lemma length_eq m : (12 * (m + 24) = 144 + 12 * m + 144)%nat.
Proof. by rewrite mulnDr addnC -[(12 * 24)%nat]/(144 + 144)%nat addnAC. Qed.
Lemma glue (F : nat -> N) (a b n : nat) (C E : N) : n = (a + b + a)%nat -> sumN F a = C -> sumN (fun i => F (a + i)%nat) b = E ->
  sumN (fun i => F (a + b + i)%nat) a = C -> sumN F n = 2 * C + E.
Proof. by move=> -> h1 h2 h3; rewrite split3 h1 h2 h3; ring. Qed.
Lemma sum_cells f m : sumN (fun i => f (cl (m + 24) i)) (12 * (m + 24)) = 2 * Cs f + N.of_nat m * Es f.
Proof. exact: (@glue (fun i => f (cl (m + 24) i)) 144 (12 * m) _ _ _ (length_eq m) (part1 f m) (part2 f (leqnn m)) (part3 f m)). Qed.
Definition Ls (g : nat -> N) : N := sumN g 12 + sumN (fun a => g (11 - a)%nat) 11.
Lemma sum_lines g m : sumN (fun I => g (li (m + 24) I)) (m + 24) = Ls g + (N.of_nat m + 1) * g 12%nat.
Proof.
have -> : (m + 24 = 12 + (m.+1 + 11))%nat by lia.
rewrite (sumN_add _ 12 (m.+1 + 11)) (sumN_add _ m.+1 11) /Ls.
have -> : sumN (fun I => g (li (12 + (m.+1 + 11)) I)) 12 = sumN g 12 by apply: sumN_ext => i h; congr g; rewrite /li; lia.
have -> : sumN (fun i => g (li (12 + (m.+1 + 11)) (12 + i))) m.+1 = N.of_nat m.+1 * g 12%nat.
  by rewrite -sumN_const; apply: sumN_ext => i h; congr g; rewrite /li; lia.
have -> : sumN (fun i => g (li (12 + (m.+1 + 11)) (12 + (m.+1 + i)))) 11 = sumN (fun a => g (11 - a)%nat) 11.
  by apply: sumN_ext => i h; congr g; rewrite /li; lia.
rewrite Nnat.Nat2N.inj_succ -N.add_1_r; ring.
Qed.
Lemma Cs_lin f g m : Cs (fun c => 2 * f c + m * g c) = 2 * Cs f + m * Cs g.
Proof. exact: (sumN_lin (fun i => f (cl0 i)) (fun i => g (cl0 i)) m 144). Qed.
Lemma Es_lin f g m : Es (fun c => 2 * f c + m * g c) = 2 * Es f + m * Es g.
Proof. exact: (sumN_lin (fun u => f (12, minn u (11 - u))%nat) (fun u => g (12, minn u (11 - u))%nat) m 12). Qed.
Lemma Ls_lin f g m : Ls (fun c => 2 * f c + m * g c) = 2 * Ls f + m * Ls g.
Proof.
rewrite /Ls (sumN_lin f g m 12) (sumN_lin (fun a => f (11 - a)%nat) (fun a => g (11 - a)%nat) m 11).
move: (sumN _ _) (sumN _ _) (sumN _ _) (sumN _ _) => a b c d; ring.
Qed.
