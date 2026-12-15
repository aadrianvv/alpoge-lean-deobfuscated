import Lean
import ErdosSzemeredi.CopyEntropyThreshold
import ErdosSzemerediArchive.CopyEntropyThreshold

example : ErdosSzemerediTeaching.CopyEntropyContractionAt = w387988.w898504.w652399 := rfl
example : ErdosSzemerediTeaching.ExplicitDyadicCopyEntropyContraction =
    w387988.w898504.w363232.w761328 := rfl
example : ErdosSzemerediTeaching.exponentialCopyThreshold =
    fun ε : ℝ => ε ^ 2 * Real.exp (-22 / ε) / 100 := rfl
example : (type_of% @ErdosSzemerediTeaching.copyPredictionErrorLeHalfTinyBudget) =
    (type_of% @w387988.w898504.w363232.archivedCopyPredictionErrorLeHalfTinyBudget) := rfl
example : (type_of% @ErdosSzemerediTeaching.copyEntropyContractsAtExponentialThreshold) =
    (type_of% @w387988.w898504.w363232.w862531) := rfl
example : (type_of% @ErdosSzemerediTeaching.copyEntropyContractsAtSmallerCap) =
    (type_of% @w387988.w898504.w363232.w635014) := rfl
example : (type_of% @ErdosSzemerediTeaching.dyadicCapLeExponentialThreshold) =
    (type_of% @w387988.w898504.w363232.w333274) := rfl
example : (type_of% @ErdosSzemerediTeaching.copyEntropyContractsAtDyadicThreshold) =
    (type_of% @w387988.w898504.w363232.w388857) := rfl


-- Check the prerequisites in this same focused replay, not in additional Lake jobs.
example : ErdosSzemerediTeaching.FiniteEntropyLawsStatement = w387988.w898504.w003576 := rfl
example : (type_of% @ErdosSzemerediTeaching.conditionalEntropyLeOfRefinement) =
    (type_of% @w387988.w898504.w403676.archivedThresholdRefinementLaw) := rfl
example : (type_of% @ErdosSzemerediTeaching.finiteEntropyLaws) =
    (type_of% @w387988.w898504.w112242) := rfl
example : ErdosSzemerediTeaching.CopyDisagreementEntropyBound = w387988.w898504.w374373 := rfl
example : (type_of% @ErdosSzemerediTeaching.entropyBoundFromRareCopyDisagreement) =
    (type_of% @w387988.w898504.w907906) := rfl

private theorem composedCopyDisagreementBound : ErdosSzemerediTeaching.CopyDisagreementEntropyBound :=
  ErdosSzemerediTeaching.entropyBoundFromRareCopyDisagreement ErdosSzemerediTeaching.finiteEntropyLaws

example : w387988.w898504.w374373 := composedCopyDisagreementBound

open Lean Elab Command

private def teachingModule : Name := `ErdosSzemeredi.CopyEntropyThreshold
private def archiveModule : Name := `ErdosSzemerediArchive.CopyEntropyThreshold
private def kernelModule : Name := `ErdosSzemeredi.TinyEntropyPrediction
private def sideModule : Name := `ErdosSzemeredi.TinyEntropySideCharges
private def logLossModule : Name := `ErdosSzemeredi.ConditionalCrossEntropy
private def factorizationModule : Name := `ErdosSzemeredi.TinyEntropyProductAverage
private def budgetModule : Name := `ErdosSzemeredi.TinyEntropyBudget
private def retainedModule : Name := `ErdosSzemeredi.TinyEntropyContraction
private def refinementModule : Name := `ErdosSzemeredi.TinyEntropyRefinement
private def finiteLawsModule : Name := `ErdosSzemeredi.ConditionalEntropyLaws
private def collisionModule : Name := `ErdosSzemeredi.CopyDisagreementEntropy

-- Neither comparison side may import the monolithic theorem or the
-- architecture file that pulls in most of the original project graph.
private def originalHeavyModules : List Name :=
  [`P.Consequences.S.SmallEntropySummandRecovery, `P.Consequences.S.SumProductProofArchitecture,
   `P.Consequences.C.ConditionalModesAndPredictionError,
   `P.Consequences.F.FiniteConditionalCrossEntropy, `P.Consequences.F.FiniteConditionalEntropyLaws,
   `P.Consequences.C.ConditionalEntropySquareSumEstimate, `P.Consequences.E.ExplicitEntropyThresholdReduction,
   `P.Consequences.E.ExplicitSumProductReductionChain]

private def checkImports (env : Environment) (start : Name) (forbidden : List Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[start]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if forbidden.contains current then
        throwError "Unexpected module in the import closure of {start}: {current}"
      let some i := env.getModuleIdx? current
        | throwError "Missing module index for {current}"
      let some data := env.header.moduleData[i.toNat]?
        | throwError "Missing import data for {current}"
      for imported in data.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

private def checkProof (env : Environment) (root : Name) (required : List Name) : CommandElabM Unit := do
  let excluded := (archiveModule :: originalHeavyModules).filterMap env.getModuleIdx?
  let originalLogLoss := ``ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy.cond_entropy_le_cross_entropy
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[root]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if current == originalLogLoss then
        throwError "The teaching proof uses the reversible log-loss theorem"
      if let some origin := env.getModuleIdxFor? current then
        if excluded.contains origin then
          throwError "The teaching proof uses a comparison-only declaration: {current}"
      let some info := env.find? current
        | throwError "Missing declaration while checking proof dependencies: {current}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for component in required do
    unless seen.contains component do
      throwError "Teaching proof {root} does not reach {component}"

run_cmd do
  let env ← getEnv
  let exponential := ``ErdosSzemerediTeaching.copyEntropyContractsAtExponentialThreshold
  let dyadic := ``ErdosSzemerediTeaching.copyEntropyContractsAtDyadicThreshold
  let halfError := ``ErdosSzemerediTeaching.copyPredictionErrorLeHalfTinyBudget
  let smallerCap := ``ErdosSzemerediTeaching.copyEntropyContractsAtSmallerCap
  let dyadicCap := ``ErdosSzemerediTeaching.dyadicCapLeExponentialThreshold
  let refinement := ``ErdosSzemerediTeaching.conditionalEntropyLeOfRefinement
  let laws := ``ErdosSzemerediTeaching.finiteEntropyLaws
  let logLoss := ``ErdosSzemerediTeaching.conditionalEntropyLeExpectedLogLoss
  let copyBound := ``ErdosSzemerediTeaching.entropyBoundFromRareCopyDisagreement
  let lawsTeaching := [refinement, laws, ``ErdosSzemerediTeaching.FiniteEntropyLawsStatement]
  let lawsArchive := [``w387988.w898504.w403676.archivedThresholdRefinementLaw,
    ``w387988.w898504.w112242, ``w387988.w898504.w003576]
  let collisionTeaching := [copyBound, ``ErdosSzemerediTeaching.CopyDisagreementEntropyBound]
  let collisionArchive := [``w387988.w898504.w907906, ``w387988.w898504.w374373]
  let composed := ``composedCopyDisagreementBound
  let teaching := [exponential, dyadic, halfError, smallerCap, dyadicCap,
    ``ErdosSzemerediTeaching.CopyEntropyContractionAt,
    ``ErdosSzemerediTeaching.ExplicitDyadicCopyEntropyContraction,
    ``ErdosSzemerediTeaching.exponentialCopyThreshold]
  let archive := [``w387988.w898504.w363232.w862531, ``w387988.w898504.w363232.w388857,
    ``w387988.w898504.w363232.archivedCopyPredictionErrorLeHalfTinyBudget,
    ``w387988.w898504.w363232.w635014, ``w387988.w898504.w363232.w333274,
    ``w387988.w898504.w652399, ``w387988.w898504.w363232.w761328]
  checkImports env teachingModule (archiveModule :: originalHeavyModules)
  checkImports env finiteLawsModule
    (archiveModule :: `P.Consequences.C.ConditionalEntropyCrossEntropyBound :: originalHeavyModules)
  checkImports env archiveModule (teachingModule :: kernelModule :: sideModule :: logLossModule ::
    factorizationModule :: budgetModule :: retainedModule :: refinementModule ::
    finiteLawsModule :: collisionModule :: originalHeavyModules)
  for (decls, expected) in [(teaching, teachingModule), (lawsTeaching, finiteLawsModule),
      (collisionTeaching, collisionModule), ([logLoss], logLossModule),
      (archive ++ lawsArchive ++ collisionArchive, archiveModule)] do
    let some origin := env.getModuleIdx? expected
      | throwError "Missing separately compiled module {expected}"
    for declaration in decls do
      unless env.getModuleIdxFor? declaration == some origin do
        throwError "Unexpected origin of {declaration}; expected {expected}"
  for declaration in [refinement, laws, copyBound, exponential, dyadic,
      ``w387988.w898504.w112242, ``w387988.w898504.w907906,
      ``w387988.w898504.w363232.w862531, ``w387988.w898504.w363232.w388857] do
    unless (← getConstInfo declaration).isTheorem do
      throwError "Expected an actual theorem for {declaration}"
  checkProof env refinement [logLoss]
  checkProof env laws [refinement, logLoss]
  checkProof env copyBound [logLoss,
    ``ArithmeticResults.SumProduct2.CouplingPrediction.exists_predictor_error_le_disagreement,
    ``ArithmeticResults.SumProduct2.ProductMinimumBound.expect_min_indicator_le_sqrt_prob]
  checkProof env composed [copyBound, laws, logLoss]
  let branches := [laws,
    ``ErdosSzemerediTeaching.smallEntropySummandRecoveryFromLaws,
    ``ErdosSzemerediTeaching.entropyBoundFromRareCopyDisagreement, halfError,
    ``ErdosSzemerediTeaching.conditionalEntropyLeExpectedLogLoss]
  checkProof env exponential branches
  checkProof env dyadic (exponential :: smallerCap :: dyadicCap :: branches)
  for declaration in teaching ++ archive ++ lawsTeaching ++ lawsArchive ++ collisionTeaching ++ collisionArchive ++ [composed] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
