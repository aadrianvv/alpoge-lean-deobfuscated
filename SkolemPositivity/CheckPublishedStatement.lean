import SkolemPositivity.PublishedStatement
import Lean

/-!
The assembly declares precisely the unchanged MIT proposition. Audit the
whole translated proof, not only the top-level constructor.
-/

set_option smartUnfolding false in
example : (type_of% @SkolemPositivityTeaching.skolemPositivity) =
    SkolemPositivity.Statement := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let declaration := ``SkolemPositivityTeaching.skolemPositivity
  unless (← getConstInfo declaration).isTheorem do
    throwError "{declaration} is not a theorem"
  let axioms ← collectAxioms declaration
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {declaration}: {extra}"
  logInfo m!"Checked {declaration} against the published proposition with axioms {axioms}"

/- Fail if the entry reaches the original proof of the complete result,
rather than composing the teaching passages. This allows explicitly named
background lemmas. -/
open Lean in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let forbidden : List Name := [
    `SkolemPositivityProof.published_result,
    `ReadingEdition.SkolemPositivityAdapter.SkolemPositivityProof.proveSkolemPositivity,
    `ArithmeticCore.Roth2.Positivity2.class_forms_and_positivity,
    `ArithmeticCore.Roth2.Positivity2.main_classification_assembly,
    `ArithmeticCore.Roth2.Positivity2.classification_of_effective_inputs]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``SkolemPositivityTeaching.skolemPositivity]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Teaching proof delegates to the original assembly: {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  let milestones : List Name := [
    ``SkolemPositivityTeaching.existsNumberFieldExpansion,
    ``SkolemPositivityTeaching.classFormOfRootExpansion,
    ``SkolemPositivityTeaching.dominantNumeratorOutweighsRemainder,
    ``SkolemPositivityTeaching.criticalClassNormalForm,
    ``SkolemPositivityTeaching.negativeIndexInCriticalPhaseWindow,
    ``SkolemPositivityTeaching.decideNonnegativityFromClassWindows,
    ``SkolemPositivityTeaching.simpleInputGivesDegreeZeroPromise]
  for milestone in milestones do
    unless seen.contains milestone do
      throwError "Teaching proof did not use the translated milestone: {milestone}"
