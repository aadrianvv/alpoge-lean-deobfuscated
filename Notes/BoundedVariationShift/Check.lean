import P.Zeta.B.BoundedVariationTranslationEstimate
import Notes.BoundedVariationShift.Proof
import Lean

set_option smartUnfolding false in
example :
    (type_of% @VariationTranslationTeaching.integralAbsSubShiftLeVariation) =
      (type_of% @ZetaTheory.BoundedVariationTranslation.integral_abs_sub_shift_le_mul_variation) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let source := ``ZetaTheory.BoundedVariationTranslation.integral_abs_sub_shift_le_mul_variation
  let teaching := ``VariationTranslationTeaching.integralAbsSubShiftLeVariation
  let some oldModule := env.getModuleIdxFor? source
    | throwError "Could not locate project-zeros P.M16279"
  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [source, teaching] do
    unless (← getConstInfo decl).isTheorem do
      throwError "Expected theorem {decl}"
    let extra := (← collectAxioms decl).filter fun name => !allowedAxioms.contains name
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
  let binderModes : Expr → List BinderInfo := fun type => Id.run do
    let mut remaining := type
    let mut modes : Array BinderInfo := #[]
    while let .forallE _ _ body mode := remaining do
      modes := modes.push mode
      remaining := body
    return modes.toList
  unless binderModes (← getConstInfo source).type == binderModes (← getConstInfo teaching).type do
    throwError "Original and teaching binder modes differ"
  let mut seen : NameSet := {}
  let mut stages : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some oldModule then
        throwError "Teaching proof delegates to the original source: {name}"
      stages := stages.insert (privateToUserName name)
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for stage in [`VariationTranslationTeaching.monotoneShiftBound,
      ``variationOnFromTo.add_self_monotoneOn, ``variationOnFromTo.abs_sub_le_sub_of_le,
      ``intervalIntegral.integral_comp_sub_right, ``intervalIntegral.integral_add_adjacent_intervals] do
    unless stages.contains stage do
      throwError "Missing the monotone decomposition, translation or boundary step {stage}"
  logInfo "Exact original type and binder modes; standard axioms only; no original proof dependency."
