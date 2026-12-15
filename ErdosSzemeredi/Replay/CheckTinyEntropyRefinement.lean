import Lean
import ErdosSzemeredi.TinyEntropyRefinement
import ErdosSzemerediArchive.TinyEntropyRefinement

example : ErdosSzemerediTeaching.TinyEntropyRefinementLaws = w387988.w898504.w003576 := rfl
example : ErdosSzemerediTeaching.TinyEntropyCopyBoundStatement = w387988.w898504.w022230 := rfl
example : (type_of% @ErdosSzemerediTeaching.smallEntropySummandRecoveryFromLaws) =
    (type_of% @w387988.w898504.w180964) := rfl

open Lean Elab Command

private def teachingModule : Name := `ErdosSzemeredi.TinyEntropyRefinement
private def archiveModule : Name := `ErdosSzemerediArchive.TinyEntropyRefinement
private def kernelModule : Name := `ErdosSzemeredi.TinyEntropyPrediction
private def sideModule : Name := `ErdosSzemeredi.TinyEntropySideCharges
private def logLossModule : Name := `ErdosSzemeredi.ConditionalCrossEntropy
private def factorizationModule : Name := `ErdosSzemeredi.TinyEntropyProductAverage
private def budgetModule : Name := `ErdosSzemeredi.TinyEntropyBudget
private def retainedModule : Name := `ErdosSzemeredi.TinyEntropyContraction
private def unneededLawsModule : Name := `ErdosSzemeredi.ConditionalEntropyLaws

-- Neither comparison side may import the monolithic theorem or the
-- architecture file that pulls in most of the original project graph.
private def originalHeavyModules : List Name :=
  [`P.Consequences.S.SmallEntropySummandRecovery, `P.Consequences.S.SumProductProofArchitecture,
   `P.Consequences.C.ConditionalModesAndPredictionError,
   `P.Consequences.F.FiniteConditionalCrossEntropy, `P.Consequences.F.FiniteConditionalEntropyLaws]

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
  let endpoint := ``ErdosSzemerediTeaching.smallEntropySummandRecoveryFromLaws
  let teaching := [endpoint, ``ErdosSzemerediTeaching.TinyEntropyRefinementLaws,
    ``ErdosSzemerediTeaching.TinyEntropyCopyBoundStatement]
  let archive := [``w387988.w898504.w180964, ``w387988.w898504.w003576,
    ``w387988.w898504.w022230, ``w387988.w898504.w435369]
  checkImports env teachingModule (archiveModule :: unneededLawsModule :: originalHeavyModules)
  checkImports env archiveModule (teachingModule :: kernelModule :: sideModule :: logLossModule ::
    factorizationModule :: budgetModule :: retainedModule :: unneededLawsModule :: originalHeavyModules)
  for (decls, expected) in [(teaching, teachingModule), (archive, archiveModule)] do
    let some origin := env.getModuleIdx? expected
      | throwError "Missing separately compiled module {expected}"
    for declaration in decls do
      unless env.getModuleIdxFor? declaration == some origin do
        throwError "Unexpected origin of {declaration}; expected {expected}"
  checkProof env endpoint
    [``ErdosSzemerediTeaching.labelledSumEntropyContractsOfTinySides,
     ``ErdosSzemerediTeaching.labelledSumEntropyLeFiveAveragedCharges,
     ``ErdosSzemerediTeaching.tinyEntropyChargesFitBudget,
     ``ErdosSzemerediTeaching.confidentMissCostLeConditionalEntropy,
     ``ErdosSzemerediTeaching.diffuseFibreCostLeConditionalEntropy,
     ``ErdosSzemerediTeaching.confidentReserveChargeIsErrorCost,
     ``ErdosSzemerediTeaching.tinyEntropyScoreNonnegative,
     ``ErdosSzemerediTeaching.tinyEntropyScoreSumLeOne,
     ``ErdosSzemerediTeaching.tinyEntropyObservedScorePositive,
     ``ErdosSzemerediTeaching.tinyEntropyScoreLogLoss,
     ``ErdosSzemerediTeaching.conditionalEntropyLeExpectedLogLoss]
  for declaration in teaching ++ archive do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
