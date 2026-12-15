import Notes.SkolemCutoffComputability.Proof
import P.Roth.S.SkolemPeriodAndBoundComputability
import Lean

/-! Compare the numerical proof with the actual reversible Edition, not a quoted archive. -/

open Lean Elab Command

namespace SkolemCutoffComputabilityReplay

private def requireOrigin (decl moduleName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? moduleName
    | throwError "Missing the separate module {moduleName}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} did not come from {moduleName}"

private def findProof (userName : Name) (owner : Option ModuleIdx) : CommandElabM Name := do
  let env ← getEnv
  if let some _ := env.find? userName then
    unless env.getModuleIdxFor? userName == owner do
      throwError "Unexpected origin for {userName}"
    return userName
  let alternatives := env.constants.fold (init := (#[] : Array Name)) fun matching name _ =>
    if privateToUserName? name == some userName &&
        env.getModuleIdxFor? name == owner then matching.push name else matching
  let [found] := alternatives.toList
    | throwError "Expected exactly one private theorem with visible name {userName}"
  return found

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | _ => []

private def sharedDefinitions : List Name := [
  ``ArithmeticCore.Roth2.Subspace2.torsionBound2,
  ``ArithmeticCore.Roth2.Subspace2.skolemResiduePeriod,
  ``ArithmeticCore.Roth2.Subspace2.polyCoeffBound,
  ``ArithmeticCore.Roth2.Subspace2.zeroSetConst,
  ``ArithmeticCore.Roth2.Subspace2.zeroThreshold,
  ``ArithmeticCore.Roth2.Subspace2.sumConstA,
  ``ArithmeticCore.Roth2.Subspace2.sumConstC,
  ``ArithmeticCore.Roth2.Subspace2.levelBound,
  ``ArithmeticCore.Roth2.Subspace2.zeroPeriodicityCutoff,
  ``ArithmeticCore.Roth2.Subspace2.zeroSearchCutoff,
  ``ArithmeticCore.Roth2.Subspace2.SkolemBoundsComputableSpec]

private def checkIndependentProof (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let libraryRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `Plausible, `LeanSearchClient, `Cli]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let userName := privateToUserName name
      if ((`ArithmeticCore).isPrefixOf userName || (`w439130).isPrefixOf userName) &&
          !(sharedDefinitions.contains name) then
        throwError "Unexpected reading-edition dependency: {name}"
      let mut libraryDependency := false
      if let some originIdx := env.getModuleIdxFor? name then
        let some origin := env.allImportedModuleNames[originIdx.toNat]?
          | throwError "Could not resolve dependency origin for {name}"
        libraryDependency := libraryRoots.any (fun moduleRoot => moduleRoot.isPrefixOf origin)
        unless libraryDependency || origin == `Notes.SkolemCutoffComputability.Proof || sharedDefinitions.contains name do
          throwError "Unexpected dependency {name} from {origin}"
      unless libraryDependency do
        let info ← getConstInfo name
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency

set_option smartUnfolding false in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let archivedModule := `P.Roth.S.SkolemPeriodAndBoundComputability
  let teachingModule := `Notes.SkolemCutoffComputability.Proof
  let some archivedIdx := env.getModuleIdx? archivedModule
    | throwError "Missing the original computability module"
  let some teachingIdx := env.getModuleIdx? teachingModule
    | throwError "Missing the teaching module"

  let comparison : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.computable_sum_range9,
      `SkolemCutoffComputabilityTeaching.computableSumOverRange),
    (`ArithmeticCore.Roth2.Subspace2.computable_skolem_period,
      `SkolemCutoffComputabilityTeaching.computeResiduePeriod),
    (`ArithmeticCore.Roth2.Subspace2.computable_skolem_aux_bound,
      `SkolemCutoffComputabilityTeaching.computeCoefficientRadius),
    (`ArithmeticCore.Roth2.Subspace2.computable_ternary_bound_of_order,
      `SkolemCutoffComputabilityTeaching.computeExponentEnvelope),
    (`ArithmeticCore.Roth2.Subspace2.computable_binary_bound_of_order,
      `SkolemCutoffComputabilityTeaching.computeDiscriminantEnvelope),
    (`ArithmeticCore.Roth2.Subspace2.computable_zero_set_aux,
      `SkolemCutoffComputabilityTeaching.computeClassIndexCutoff),
    (`ArithmeticCore.Roth2.Subspace2.computable_zero_set_bound,
      `SkolemCutoffComputabilityTeaching.computePeriodicityCutoff),
    (`ArithmeticCore.Roth2.Subspace2.computable_skolem_bound_of,
      `SkolemCutoffComputabilityTeaching.computeFirstZeroCutoff),
    (`ArithmeticCore.Roth2.Subspace2.computable_skolem_period_and_bounds,
      `SkolemCutoffComputabilityTeaching.computableSkolemPeriodAndCutoffs)]
  let allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]
  for (oldVisible, newVisible) in comparison do
    let old ← findProof oldVisible (some archivedIdx)
    let new ← findProof newVisible (some teachingIdx)
    requireOrigin old archivedModule
    requireOrigin new teachingModule
    let a ← getConstInfo old
    let b ← getConstInfo new
    unless a.isTheorem && b.isTheorem && a.levelParams.length == b.levelParams.length &&
        binderModes a.type == binderModes b.type do
      throwError "The original proof and teaching proof differ in binders: {new}"
    let newType := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
    let same ← liftTermElabM <| Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq a.type newType
    unless same do
      throwError "Full type mismatch: {old} vs. {new}"
    for name in [old, new] do
      let axioms ← collectAxioms name
      unless axioms.all allowedAxioms.contains do
        throwError "Unexpected axioms in {name}: {axioms}"
    checkIndependentProof new
    logInfo m!"Exact type, standard axioms and independent proof: {newVisible}"

  let stages : List (Name × List Name) := [
    (`SkolemCutoffComputabilityTeaching.computeExponentEnvelope, [`SkolemCutoffComputabilityTeaching.computableRectangleSum]),
    (`SkolemCutoffComputabilityTeaching.computeDiscriminantEnvelope, [`SkolemCutoffComputabilityTeaching.computableRectangleSum]),
    (`SkolemCutoffComputabilityTeaching.computableRectangleSum, [`SkolemCutoffComputabilityTeaching.computableSumOverRange]),
    (`SkolemCutoffComputabilityTeaching.computePeriodicityCutoff, [
      `SkolemCutoffComputabilityTeaching.computableSumOverRange, `SkolemCutoffComputabilityTeaching.computeClassIndexCutoff]),
    (`SkolemCutoffComputabilityTeaching.computeFirstZeroCutoff, [
      `SkolemCutoffComputabilityTeaching.computePeriodicityCutoff, `SkolemCutoffComputabilityTeaching.computeResiduePeriod]),
    (`SkolemCutoffComputabilityTeaching.computableSkolemPeriodAndCutoffs, [
      `SkolemCutoffComputabilityTeaching.computeResiduePeriod, `SkolemCutoffComputabilityTeaching.computePeriodicityCutoff,
      `SkolemCutoffComputabilityTeaching.computeFirstZeroCutoff])]
  for (parent, children) in stages do
    let parentName ← findProof parent (some teachingIdx)
    let dependencies := (← getConstInfo parentName).getUsedConstantsAsSet
    for child in children do
      let childName ← findProof child (some teachingIdx)
      unless dependencies.contains childName do
        throwError "Missing an intended stage {child} in {parent}"
  let finalType := (← getConstInfo ``SkolemCutoffComputabilityTeaching.computableSkolemPeriodAndCutoffs).type
  unless finalType.isConstOf ``ArithmeticCore.Roth2.Subspace2.SkolemBoundsComputableSpec do
    throwError "The original common specification was not retained"
  logInfo "The original complete computations use the shared rectangle fold and separate output cutoffs."

end SkolemCutoffComputabilityReplay
