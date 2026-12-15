import P.Roth.C.ContinuousRootNonnegativityPropagation
import SkolemPositivity.PropagateStableNonnegativity
import Lean

open ArithmeticCore.Roth2.Positivity2
open SkolemPositivityTeaching

set_option smartUnfolding false in
example :
    (type_of% @rootBranchIsLocallyZero) =
      (type_of% @eventually_zero_of_root_or_zero) := rfl

set_option smartUnfolding false in
example :
    (type_of% @propagateNonnegativityAlongOpenRay) =
      (type_of% @nonneg_of_eventually_nonneg_root) := rfl

open Lean in
run_cmd do
  let replacements := [(``eventually_zero_of_root_or_zero, ``rootBranchIsLocallyZero),
    (``nonneg_of_eventually_nonneg_root, ``propagateNonnegativityAlongOpenRay)]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let some sourceModule := env.getModuleIdx? `P.Roth.C.ContinuousRootNonnegativityPropagation
    | throwError "Missing the original P.M82547 Edition module"
  for (archived, readable) in replacements do
    let originalAxioms ← collectAxioms archived
    let readableAxioms ← collectAxioms readable
    unless (originalAxioms.all fun n => allowed.contains n) &&
        (readableAxioms.all fun n => originalAxioms.contains n) &&
        (originalAxioms.all fun n => readableAxioms.contains n) do
      throwError "Axiom mismatch for {readable}: {originalAxioms}, {readableAxioms}"
    let some info := env.find? readable
      | throwError "Missing teaching declaration: {readable}"
    let direct := info.getUsedConstantsAsSet
    for used in direct do
      if env.getModuleIdxFor? used == some sourceModule then
        throwError "Teaching proof delegates to the original module via {used}"
    if readable == ``propagateNonnegativityAlongOpenRay then
      unless direct.contains ``rootBranchIsLocallyZero do
        throwError "Missing the local zero-branch step"
  logInfo "Both complete types and standard axiom sets match; the connected-ray proof uses the new local step."
