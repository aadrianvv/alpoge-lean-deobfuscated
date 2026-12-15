import P.Roth.P.PositivityClassificationAssembly
import SkolemPositivity.ClassificationAssembly
import Lean

/-!
Comparison for the project-03 P.M44675 teaching draft. No extra hypotheses are
allowed in the teaching declarations: these are equalities of their entire types.
-/

open ArithmeticCore.Roth2.Positivity2 SkolemPositivityTeaching

set_option smartUnfolding false in
example : (type_of% @restrictClassDichotomy) = (type_of% @dichotomy_of_imp) := rfl
set_option smartUnfolding false in
example : (type_of% @stableOrOscillatingOfDominantDegreeZero) =
    (type_of% @stable_or_oscillating_of_degree_zero) := rfl
set_option smartUnfolding false in
example : (type_of% @assemblePositivityClassification) =
    (type_of% @main_classification_assembly) := rfl

open Lean in
run_cmd do
  for declaration in [``restrictClassDichotomy, ``stableOrOscillatingOfDominantDegreeZero,
      ``assemblePositivityClassification] do
    let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
    let extra := (← collectAxioms declaration).filter fun axiomName =>
      !(allowed.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {declaration}: {extra}"
