import SkolemPositivity.TorusNonnegativityFromEliminant
import Lean

open ArithmeticCore.Roth2.Positivity2
open SkolemPositivityTeaching

set_option smartUnfolding false in
example :
    (type_of% @torusNonnegativeAfterEliminantCutoff) =
      (type_of% @torus_nonneg_of_eliminant_ne_zero) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let readable := ``torusNonnegativeAfterEliminantCutoff
  let archived := ``torus_nonneg_of_eliminant_ne_zero
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let originalAxioms ← collectAxioms archived
  let readableAxioms ← collectAxioms readable
  unless (originalAxioms.all fun n => allowed.contains n) &&
      (readableAxioms.all fun n => originalAxioms.contains n) &&
      (originalAxioms.all fun n => readableAxioms.contains n) do
    throwError "Axiom mismatch: {originalAxioms}, {readableAxioms}"
  let forbidden := [archived, ``nonneg_of_eventually_nonneg_root, ``eventually_zero_of_root_or_zero]
  let required := [``leading_coeff_vanishes_at_torus_min, ``propagateNonnegativityAlongOpenRay,
    ``rootBranchIsLocallyZero]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[readable]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Proof delegates to the archived nonnegativity proof: {name}"
      -- Mathlib cannot refer to this project's declarations.
      let inProject := match env.getModuleIdxFor? name with
        | none => true
        | some idx =>
          let owner := env.header.moduleNames[idx.toNat]!
          (`P.Roth).isPrefixOf owner || (`SkolemPositivity).isPrefixOf owner
      if inProject then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for name in required do
    unless seen.contains name do
      throwError "Missing the minimum relation or the new connected-ray step: {name}"
  logInfo "Exact original type and standard axiom set match; the new connected-ray proof is used."
