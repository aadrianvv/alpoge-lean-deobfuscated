import P.Zeta.L.LaplaceVerticalDecay
import Notes.BoundedVariationShift.Laplace
import Lean

set_option smartUnfolding false in
example :
    @LaplaceHalfWaveTeaching.truncatedLaplace =
      @ZetaTheory.ExplicitFormula.truncatedLaplace := rfl

set_option smartUnfolding false in
example :
    (type_of% @LaplaceHalfWaveTeaching.laplaceDecayOnStrip) =
      (type_of% @ZetaTheory.ExplicitFormula.laplace_decay_on_strip) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let source := ``ZetaTheory.ExplicitFormula.laplace_decay_on_strip
  let teaching := ``LaplaceHalfWaveTeaching.laplaceDecayOnStrip
  let originals := [source, ``ZetaTheory.ExplicitFormula.truncatedLaplace,
    ``ZetaTheory.BoundedVariationTranslation.integral_abs_sub_shift_le_mul_variation]
  let banned ← originals.mapM fun name => do
    let some owner := env.getModuleIdxFor? name | throwError "Could not locate original {name}"
    pure owner
  let binderModes : Expr → List BinderInfo := fun type => Id.run do
    let mut remaining := type
    let mut modes : Array BinderInfo := #[]
    while let .forallE _ _ body mode := remaining do
      modes := modes.push mode
      remaining := body
    return modes.toList
  unless binderModes (← getConstInfo source).type == binderModes (← getConstInfo teaching).type do
    throwError "Original and teaching binder modes differ"
  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [source, teaching, ``LaplaceHalfWaveTeaching.truncatedLaplace] do
    let extra := (← collectAxioms decl).filter fun name => !allowedAxioms.contains name
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl}: {extra}"
  let mut seen : NameSet := {}
  let mut stages : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if banned.any (fun n => env.getModuleIdxFor? name == some n) then
        throwError "Teaching proof delegates to an original proof module: {name}"
      stages := stages.insert (privateToUserName name)
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for stage in [`LaplaceHalfWaveTeaching.halfWaveIntegralLe,
      `LaplaceHalfWaveTeaching.halfWavePhase, `LaplaceHalfWaveTeaching.halfPeriodSign,
      `LaplaceHalfWaveTeaching.weightedIntegralSplit, `LaplaceHalfWaveTeaching.combineBoundaryBounds,
      ``VariationTranslationTeaching.integralAbsSubShiftLeVariation] do
    unless stages.contains stage do
      throwError "Missing the half-wave, boundary or bounded-variation step {stage}"
  logInfo "Exact original transform definition, theorem type, binder modes and independent proof stages."
