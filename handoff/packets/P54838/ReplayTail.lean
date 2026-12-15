open ArithmeticCore.PrimeBounds PrimeSelectionErrorTeaching

set_option smartUnfolding false in
example : (type_of% @stageErrorFitsThreshold) = (type_of% @mul_inv_le_of_le) := rfl
set_option smartUnfolding false in
example : (type_of% @stageAttachmentFitsAmplification) = (type_of% @combined_error_le_geometric) := rfl

#print axioms stageErrorFitsThreshold
#print axioms stageAttachmentFitsAmplification
#print axioms mul_inv_le_of_le
#print axioms combined_error_le_geometric

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``stageErrorFitsThreshold, ``stageAttachmentFitsAmplification,
      ``mul_inv_le_of_le, ``combined_error_le_geometric] do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := [``mul_inv_le_of_le, ``combined_error_le_geometric,
    `ArithmeticCore.PrimeBounds.lengthToSelectionReduction_holds]
  let required := [`PrimeSelectionErrorTeaching.inputOverheadBelow,
    `PrimeSelectionErrorTeaching.denominatorWeightedFitsInputScale,
    `PrimeSelectionErrorTeaching.groupedTailFits,
    `PrimeSelectionErrorTeaching.attachmentProductFits,
    ``ArithmeticCore.ConstantTuple2.theta_eq_inv_nat,
    ``ArithmeticCore.ConstantTuple2.Sized2.geometric_factor_le_pow]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``stageErrorFitsThreshold, ``stageAttachmentFitsAmplification]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Unexpected use of {name}"
      if (env.getModuleIdxFor? name).isNone then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for stage in required do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Missing the actual new stage {stage}"
  logInfo "Exact original two error-budget types and both genuine arithmetic proof stages"
