"""gen_tables.py certificate.txt out.v -- writes a certificate as Coq tables, with the theorem that reduces the result to one statement about this board.
   Files for one K (cover_k24.txt, cover_k25.txt) and the file for all K >= 26 (cover_c8.txt) are recognised by their first word."""
import sys
HEAD = '''From mathcomp Require Import all_ssreflect ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import mathcomp_extra boolp classical_sets functions cardinality fsbigop set_interval.
From mathcomp Require Import reals ereal signed topology normedtype sequences measure lebesgue_measure numfun lebesgue_integral.
From Coq Require Import NArith.
Set Implicit Arguments. Unset Strict Implicit. Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Require Import SumN Packing Grid Board Finite Classes Mass Window Transfer Family Main.

'''
def table(name, rows): return "Definition %s : list (list N) := (\n%s :: nil)%%N.\n" % (name, " ::\n".join("(" + "::".join(r) + "::nil)" for r in rows))
def finite(tok):
    K, v = int(tok[1]), tok[4:]; n = 12 * K; m = n // 2; h = K // 2; assert len(v) == m * m + h * m
    return table("area_tab", [v[i * m:(i + 1) * m] for i in range(m)]) + table("line_tab", [v[m * m + i * m:m * m + (i + 1) * m] for i in range(h)]) + f'''Definition get (t : list (list N)) (i j : nat) : N := List.nth j (List.nth i t nil) N0.
Definition fold (n i : nat) : nat := if (i < n)%nat then i else (n + n - 1 - i)%nat.
(* density of the cell (i,j), and of piece j of the lines x = I and y = I, in the whole container *)
Definition W (i j : nat) : N := get area_tab (fold {m} i) (fold {m} j).
Definition T (I j : nat) : N := if I is I'.+1 then get line_tab ((if (I <= {h})%nat then I else {K} - I) - 1)%nat (fold {m} j) else N0.

Lemma mass_ok : N.ltb (massN {n} {K} W T) (N.mul (N.of_nat {K*K-8}) (N.mul 144 two32)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem reduction_{K} (R : realType) :
  (forall q : usq R, closed_sq q `<=` obox {K}%:R -> (1 <= board R {n} {K} W T (closed_sq q))%E) -> optimal {K*K-8} ({K}%:R : R).
Proof. by move=> cov; apply: (@board_optimal R {n} {K} {K*K-8} W T); [| exact: mass_ok | exact: cov]. Qed.
Print Assumptions reduction_{K}.
'''
def family(tok):
    assert tok[:4] == ["COVER", "12", "12", str(2 ** 32)]; pos = 4; area = []; line = {}
    for a in range(13):
        for b in range(a + 1):
            assert (int(tok[pos + 1]), int(tok[pos + 2])) == (a, b); pos += 3
            area.append(tok[pos:pos + 144]); line[a, b] = tok[pos + 144:pos + 156]; second = tok[pos + 156:pos + 168]; pos += 168
            assert a != b or second == line[a, b]; line[b, a] = second
    assert pos == len(tok)
    return table("area_tab", area) + table("line_tab", [line[a, b] for a in range(13) for b in range(13)]) + '''Definition get (t : list (list N)) (i j : nat) : N := List.nth j (List.nth i t nil) N0.
(* density of the cell with offset (u,v) in a block of class (a,b); density of piece v of a line of class a in a row of class b *)
Definition A (c d : nat * nat) : N := let (a, u) := c in let (b, v) := d in
  if (b <= a)%nat then get area_tab (a * a.+1 %/ 2 + b)%nat (12 * u + v)%nat else get area_tab (b * b.+1 %/ 2 + a)%nat (12 * v + u)%nat.
Definition L (a : nat) (d : nat * nat) : N := let (b, v) := d in get line_tab (13 * a + b)%nat v.

Lemma mass_ok : mass_check A L. Proof. vm_compute. reflexivity. Qed.

Theorem reduction_26up (R : realType) :
  (forall q : usq R, closed_sq q `<=` obox 27%:R -> (1 <= bd R A L 27 (closed_sq q))%E) ->
  forall K, (26 <= K)%nat -> optimal (K * K - 8)%nat (K%:R : R).
Proof. move=> cov; exact: (@family_optimal R A L 27 erefl mass_ok cov). Qed.
Print Assumptions reduction_26up.
'''
tok = open(sys.argv[1]).read().split(); assert tok[2] == "12" and tok[3] == str(2 ** 32)
name = sys.argv[2].rsplit("/", 1)[-1]; src = sys.argv[1].rsplit("/", 1)[-1]
open(sys.argv[2], "w").write("(* %s -- the certificate %s; densities are multiplied by 2^32. Written by gen_tables.py. *)\n" % (name, src) + HEAD + (finite(tok) if tok[0] == "FINITE" else family(tok)))
