import P.Roth.D.DecisionFromClassDichotomy
import SkolemPositivity.DecisionsFromClassWindows
import Lean

/-!
Project 03 · P.M48845. Compare all three public declarations of the teaching
rewrite with the reversible source. The private tail certificate is a new
factoring of the original proof and is covered by its callers' axiom audits.
-/

open ArithmeticCore.Roth2.Positivity2 SkolemPositivityTeaching

set_option smartUnfolding false in
example : (type_of% @assembleTameClassDichotomy) = (type_of% @tame_dichotomy_assembly_holds) := rfl
set_option smartUnfolding false in
example : (type_of% @listRecurrenceSignDichotomy) = (type_of% @list_recurrence_sign_dichotomy) := rfl
set_option smartUnfolding false in
example : (type_of% @decideNonnegativityFromClassWindows) =
    (type_of% @dichotomy_implies_decision_holds) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [``assembleTameClassDichotomy, ``listRecurrenceSignDichotomy,
      ``decideNonnegativityFromClassWindows] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {declaration}: {extra}"
    logInfo m!"Checked {declaration} with axioms {axioms}"
