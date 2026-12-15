import P.Roth.S.SingleCoordinateHeightBound
import SkolemZero.CoordinateFormHeight
import Lean

open ArithmeticCore.Roth2.Subspace2
open SkolemZeroTeaching
open Lean Elab Command

set_option smartUnfolding false in
example :
    (type_of% @coordinateFormHeightLe) =
      (type_of% @form_height_single_le) := rfl

/-- Look up a private step through the proof that uses it, rather than
assuming a particular numeric suffix in Lean's generated private name. -/
private def requirePrivateStep (env : Environment) (proof step : Name) :
    CommandElabM ConstantInfo := do
  let some root := env.find? proof | throwError "Missing comparison proof {proof}"
  for dep in root.getUsedConstantsAsSet do
    if isPrivateName dep && privateToUserName dep == step then
      let some result := env.find? dep | throwError "Missing private comparison step {dep}"
      return result
  throwError "{proof} does not use expected private step {step}"

run_cmd do
  let env ← getEnv
  let readable := ``coordinateFormHeightLe
  let source := ``form_height_single_le
  let readableLocal ← requirePrivateStep env readable `SkolemZeroTeaching.supOfSingleCoordinateLe
  let sourceLocal ← requirePrivateStep env source
    `ArithmeticCore.Roth2.Subspace2.iSup_cons_single_le
  unless ← liftTermElabM (Meta.isDefEq readableLocal.type sourceLocal.type) do
    throwError "The private one-coordinate supremum types differ"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (translated, archived) in [(readable, source), (readableLocal.name, sourceLocal.name)] do
    let originalAxioms ← collectAxioms archived
    let readableAxioms ← collectAxioms translated
    unless (originalAxioms.all allowed.contains) &&
        (readableAxioms.all originalAxioms.contains) && (originalAxioms.all readableAxioms.contains) do
      throwError "Axiom mismatch for {translated}, {archived}: {readableAxioms}, {originalAxioms}"
    logInfo m!"Compared {translated} and {archived} with axioms {readableAxioms}"
  -- Check that the proof uses the coordinate selection, not the source theorem.
  let generalized ← requirePrivateStep env readableLocal.name
    `SkolemZeroTeaching.supOfAugmentedSelectionLe
  let some sourceModule := env.getModuleIdx? `P.Roth.S.SingleCoordinateHeightBound
    | throwError "Missing the original P.M98213 Edition module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.CoordinateFormHeight
    | throwError "Missing the teaching module"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let owner := env.getModuleIdxFor? name
      if owner == some sourceModule then
        throwError "Teaching proof delegates to the original P.M98213 module via {name}"
      if owner == some teachingModule then
        let some info := env.find? name | throwError "Missing teaching dependency {name}"
        for dep in info.getUsedConstantsAsSet do
          unless seen.contains dep do pending := pending.push dep
  unless (seen.contains generalized.name) && (seen.contains ``form_height_le_of_norm_le) do
    throwError "Missing the coordinate selection or place-to-global comparison"
