(* SumN.v -- finite sums of binary natural numbers, for tables with large entries. *)
From Coq Require Import NArith.
From mathcomp Require Import all_ssreflect.
Fixpoint sumN (f : nat -> N) (n : nat) : N := if n is m.+1 then N.add (sumN f m) (f m) else N0.
