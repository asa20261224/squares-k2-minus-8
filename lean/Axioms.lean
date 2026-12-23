import SqCover.Main
/-! Lists the axioms behind the main theorem. The command fails if one of them is neither one of Lean's three standard axioms nor the result
of a computation: an axiom that `native_decide` added to a theorem `T : P`, and that says `decide P = true`.

Run it with `lake env lean Axioms.lean` after `lake build`. -/
open Lean Elab Command Meta

/-- the theorem `T` for an axiom with the name `T._native.native_decide.ax_…` -/
def computation? : Name → Option Name
  | .str (.str (.str T "_native") "native_decide") _ => some T
  | _ => none

def listAxioms (theorem_ : Name) : MetaM Unit := do
  let mut n : Nat := 0
  let mut out : Array String := #[]
  for a in (← collectAxioms theorem_).qsort Name.lt do
    match computation? a with
    | some T =>
      let some (.axiomInfo i) := (← getEnv).find? a | throwError "{a} is not an axiom"
      let P := (← getConstInfo T).type
      let some (_, l, r) := i.type.eq? | throwError "unexpected statement of {a}"
      unless l.isAppOfArity ``Decidable.decide 2 && l.getArg! 0 == P && r.isConstOf ``true do throwError "unexpected statement of {a}"
      n := n + 1
      out := out.push s!"  computation {n}: {← ppExpr P}"
    | none =>
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do throwError "unexpected axiom {a}"
      out := out.push s!"  standard axiom {a}"
  logInfo m!"{theorem_} uses {n} computations and {out.size - n} standard axioms:\n{"\n".intercalate out.toList}"

set_option format.width 160
run_cmd liftTermElabM <| listAxioms ``SqCover.isLeast_of_tests
run_cmd liftTermElabM <| listAxioms ``SqCover.isLeast_large
run_cmd liftTermElabM <| listAxioms ``SqCover.main
run_cmd liftTermElabM <| listAxioms ``SqCover.main_range
run_cmd liftTermElabM <| listAxioms ``SqCover.side_eq
#print axioms SqCover.main
