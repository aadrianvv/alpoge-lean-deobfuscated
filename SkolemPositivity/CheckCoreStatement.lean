import SkolemPositivity.CoreStatement
import Lean

/-!
The low-cost check verifies the entire assembly with its two arithmetic
inputs explicit. It is not a substitute for CheckPublishedStatement.
-/

open ArithmeticCore.Roth2.Subspace2
open SkolemPositivityTeaching

set_option smartUnfolding false in
example : (type_of% @skolemPositivityFromArithmetic) =
    (ComputableInfinitePlaceSumBounds → ComputableGeneratorDiscriminantBounds →
      SkolemPositivity.Statement) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let declaration := ``SkolemPositivityTeaching.skolemPositivityFromArithmetic
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {declaration}: {extra}"
  logInfo m!"Checked {declaration} with the two explicit arithmetic inputs and axioms {axioms}"
