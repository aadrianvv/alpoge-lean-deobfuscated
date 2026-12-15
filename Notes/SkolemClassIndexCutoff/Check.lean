import Notes.SkolemClassIndexCutoff.Proof
import Notes.SkolemClassIndexCutoff.Replay.OriginalPassages
import Lean

/-!
The comparison imports the teaching proofs and the genuine archived
passages through distinct modules. It checks full types and definition
values, permitted axioms, and actual proof dependencies.
-/

open Lean Elab Command

namespace SkolemClassIndexCutoffReplay

private def archiveModule : Name := `Notes.SkolemClassIndexCutoff.Replay.OriginalPassages

private def requireOrigin (decl moduleName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? moduleName
    | throwError "Missing the expected module {moduleName}"
  unless env.getModuleIdxFor? decl == some idx do
    throwError "{decl} did not come from {moduleName}"

/-- Recover an actual private theorem from an archived enclosing proof. -/
private def privateDependency (owner shortName : Name) : CommandElabM Name := do
  let mut candidates := #[]
  for dep in (← getConstInfo owner).getUsedConstantsAsSet do
    if privateToUserName? dep == some shortName then
      candidates := candidates.push dep
  match candidates.toList with
  | [found] => return found
  | _ => throwError "Expected exactly one private dependency {shortName} in {owner}; got {candidates}"

/-- Definitional equality also works on the deeply nested cutoff data. -/
private def requireDefEq (old new : Expr) (description : String) : CommandElabM Unit := do
  let same ← liftTermElabM <| Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq old new
  unless same do
    throwError "{description}"

private def checkStandardAxioms (proofName : Name) : CommandElabM Unit := do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms proofName
  let unexpected := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in {proofName}: {unexpected}"

private def checkIndependentProof (root : Name) (required : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let libraryRoots : List Name := [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq,
    `ProofWidgets, `ImportGraph, `Plausible, `LeanSearchClient, `Cli]
  let mut seen : NameSet := {}
  let mut usedNames : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let userName := privateToUserName name
      usedNames := usedNames.insert userName
      if (`w439130).isPrefixOf userName then
        throwError "The teaching proof uses an archive declaration: {name}"
      let mut libraryDependency := false
      if let some originIdx := env.getModuleIdxFor? name then
        let some origin := env.allImportedModuleNames[originIdx.toNat]?
          | throwError "Could not read the origin module of {name}"
        libraryDependency := libraryRoots.any (fun moduleRoot => moduleRoot.isPrefixOf origin)
        unless libraryDependency ||
            ((`Notes.SkolemClassIndexCutoff).isPrefixOf origin &&
              !(`Notes.SkolemClassIndexCutoff.Replay).isPrefixOf origin) ||
            origin == `Notes.CubicDiscriminantBound.StatementData do
          throwError "Unexpected dependency {name} from {origin}"
      -- Mathlib and its packages predate and cannot import this teaching topic.
      -- collectAxioms above still checks the entire kernel dependency closure.
      unless libraryDependency do
        let some info := env.find? name
          | throwError "Could not inspect dependency {name}"
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  for stage in required do
    unless usedNames.contains stage do
      throwError "Missing expected proof stage {stage} in the closure of {root}"

set_option smartUnfolding false in
set_option maxHeartbeats 32000000 in
run_cmd do
  let rootHelper ← privateDependency ``w439130.v447140.v804606.w708533 `w439130.v447140.v804606.w640553
  let finiteHelper ← privateDependency ``w439130.v447140.v804606.w275519 `w439130.v447140.v804606.w439816
  let placeHelper ← privateDependency ``w439130.v447140.v804606.w275519 `w439130.v447140.v804606.w343847
  let sumHelper ← privateDependency ``w439130.v447140.v804606.archivedNonzeroEvaluationContradictsLateZero
    `w439130.v447140.v804606.w633393

  let definitions : List (Name × Name × Name) := [
    (``CubicDiscriminantTeaching.infiniteTupleNorm,
      ``w439130.v447140.v804606.w467041, `Notes.CubicDiscriminantBound.StatementData),
    (``CubicDiscriminantTeaching.finiteTupleNorm,
      ``w439130.v447140.v804606.w369295, `Notes.CubicDiscriminantBound.StatementData),
    (``CubicDiscriminantTeaching.relativeTupleMultiplicativeHeight,
      ``w439130.v447140.v804606.w126728, `Notes.CubicDiscriminantBound.StatementData),
    (``CubicDiscriminantTeaching.generatorAbsoluteLogHeight,
      ``w439130.v447140.v804606.w819823, `Notes.CubicDiscriminantBound.StatementData),
    (``CubicDiscriminantTeaching.generatorDiscriminantBound,
      ``w439130.v447140.v804606.w548476, `Notes.CubicDiscriminantBound.StatementData),
    (``CubicDiscriminantTeaching.GeneratorDiscriminantBounds,
      ``w439130.v447140.v804606.w937905, `Notes.CubicDiscriminantBound.StatementData),
    (``SkolemClassIndexCutoffData.exponentialPolynomialHeight,
      ``w439130.v447140.v804606.w561748, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.hasNondegenerateBases,
      ``w439130.v447140.v804606.w792472, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.exponentialPolynomialZeroBound,
      ``w439130.v447140.v804606.w339044, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.ExponentialPolynomialZeroBounds,
      ``w439130.v447140.v804606.w955737, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.torsionBound2,
      ``w439130.v447140.v804606.w026530, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.exponentialPolynomialValue,
      ``w439130.v447140.v804606.w321188, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.IsIntegralWithHouseBound,
      ``w439130.v447140.v804606.w091271, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.skolemResiduePeriod,
      ``w439130.v447140.v804606.w558593, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.polyCoeffBound,
      ``w439130.v447140.v804606.w620534, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.zeroSetConst,
      ``w439130.v447140.v804606.w103718, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.zeroThreshold,
      ``w439130.v447140.v804606.w014511, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.sumConstA,
      ``w439130.v447140.v804606.w650601, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.sumConstC,
      ``w439130.v447140.v804606.w939136, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.levelBound,
      ``w439130.v447140.v804606.w822122, `Notes.SkolemClassIndexCutoff.StatementData),
    (``SkolemClassIndexCutoffData.FormHeightLeLogHouseSpec,
      ``w439130.v447140.v804606.w115898, `Notes.SkolemClassIndexCutoff.StatementData)]
  for (new, old, moduleName) in definitions do
    requireOrigin new moduleName
    requireOrigin old archiveModule
    let newInfo ← getConstInfo new
    let oldInfo ← getConstInfo old
    requireDefEq oldInfo.type newInfo.type s!"Definition type mismatch: {old} vs. {new}"
    let some newValue := newInfo.value? | throwError "Not a definition: {new}"
    let some oldValue := oldInfo.value? | throwError "Not a definition: {old}"
    requireDefEq oldValue newValue s!"Definition value mismatch: {old} vs. {new}"

  let proofs : List (Name × Name × Name × List Name) := [
    (rootHelper,
      ``SkolemZeroTeaching.existsConjugateNormAtLeastOne,
      `Notes.SkolemClassIndexCutoff.IntegerRootFromConjugateCoefficients, []),
    (``w439130.v447140.v804606.w708533,
      ``SkolemZeroTeaching.integerRootAbsLeOfConjugateCoefficientBound,
      `Notes.SkolemClassIndexCutoff.IntegerRootFromConjugateCoefficients, [
      ``SkolemZeroTeaching.existsConjugateNormAtLeastOne,
      `SkolemZeroTeaching.cauchyBoundLeOfLargeLeadingCoeff,
      ``Polynomial.IsRoot.norm_lt_cauchyBound]),
    (finiteHelper,
      ``SkolemZeroTeaching.finitePlaceLeOneOfIntegral,
      `Notes.SkolemClassIndexCutoff.FormHeightFromIntegralHouseBounds, []),
    (placeHelper,
      ``SkolemZeroTeaching.formHeightLeLogOfPlaceBounds,
      `Notes.SkolemClassIndexCutoff.FormHeightFromIntegralHouseBounds, [
      `SkolemZeroTeaching.paddedSupremumBetween,
      ``NumberField.InfinitePlace.sum_mult_eq]),
    (``w439130.v447140.v804606.w275519,
      ``SkolemZeroTeaching.formHeightLeLogOfIntegralHouseBound,
      `Notes.SkolemClassIndexCutoff.FormHeightFromIntegralHouseBounds, [
      ``SkolemZeroTeaching.finitePlaceLeOneOfIntegral,
      ``SkolemZeroTeaching.formHeightLeLogOfPlaceBounds]),
    (sumHelper,
      ``SkolemZeroTeaching.entryLeRectangularSum,
      `Notes.SkolemClassIndexCutoff.NonzeroEvaluationCutoff, []),
    (``w439130.v447140.v804606.archivedAllEvaluationsVanishContradictsLateIndex,
      ``SkolemZeroTeaching.allEvaluationsVanishContradictsLateIndex,
      `Notes.SkolemClassIndexCutoff.AllVanishingEvaluations, [
      ``SkolemZeroTeaching.integerRootAbsLeOfConjugateCoefficientBound,
      `SkolemZeroTeaching.rootAllowanceLeLevelBound,
      ``SkolemClassIndexCutoffData.levelBound]),
    (``w439130.v447140.v804606.archivedNonzeroEvaluationContradictsLateZero,
      ``SkolemZeroTeaching.nonzeroEvaluationContradictsLateZero,
      `Notes.SkolemClassIndexCutoff.NonzeroEvaluationCutoff, [
      ``SkolemZeroTeaching.entryLeRectangularSum,
      ``SkolemClassIndexCutoffData.FormHeightLeLogHouseSpec,
      ``SkolemClassIndexCutoffData.ExponentialPolynomialZeroBounds,
      ``CubicDiscriminantTeaching.GeneratorDiscriminantBounds,
      ``SkolemClassIndexCutoffData.levelBound]),
    (``w439130.v447140.v804606.archivedLateZeroImpossibleForNonemptyGroupedForm,
      ``SkolemZeroTeaching.lateZeroImpossibleForNonemptyGroupedForm,
      `Notes.SkolemClassIndexCutoff.Proof, [
      ``SkolemZeroTeaching.allEvaluationsVanishContradictsLateIndex,
      ``SkolemZeroTeaching.nonzeroEvaluationContradictsLateZero,
      ``SkolemZeroTeaching.formHeightLeLogOfIntegralHouseBound])]
  for (old, new, moduleName, requiredStages) in proofs do
    requireOrigin new moduleName
    requireOrigin old archiveModule
    let oldInfo ← getConstInfo old
    let newInfo ← getConstInfo new
    unless oldInfo.isTheorem && newInfo.isTheorem do
      throwError "Expected theorems: {old}, {new}"
    requireDefEq oldInfo.type newInfo.type s!"Full proof type mismatch: {old} vs. {new}"
    checkStandardAxioms old
    checkStandardAxioms new
    checkIndependentProof new requiredStages
    logInfo m!"Exact type, standard axioms and independent proof: {new}"
  logInfo m!"Matched {definitions.length} definition types and values, including the actual A/C inputs and level bound"

end SkolemClassIndexCutoffReplay
