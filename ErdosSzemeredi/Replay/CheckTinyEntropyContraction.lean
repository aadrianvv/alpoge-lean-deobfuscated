import Lean
import ErdosSzemeredi.TinyEntropyContraction
import ErdosSzemerediArchive.TinyEntropyContraction

example : (type_of% @ErdosSzemerediTeaching.labelledSumEntropyContractsOfTinySides) =
    (type_of% @w387988.w898504.archivedLabelledSumEntropyContractsOfTinySides) := rfl

open Lean Elab Command

private def teachingModule : Name := `ErdosSzemeredi.TinyEntropyContraction
private def archiveModule : Name := `ErdosSzemerediArchive.TinyEntropyContraction
private def kernelModule : Name := `ErdosSzemeredi.TinyEntropyPrediction
private def sideModule : Name := `ErdosSzemeredi.TinyEntropySideCharges
private def logLossModule : Name := `ErdosSzemeredi.ConditionalCrossEntropy
private def factorizationModule : Name := `ErdosSzemeredi.TinyEntropyProductAverage
private def budgetModule : Name := `ErdosSzemeredi.TinyEntropyBudget

-- Neither comparison side may import the monolithic theorem or the
-- architecture file that pulls in most of the original project graph.
private def originalHeavyModules : List Name :=
  [`P.Consequences.S.SmallEntropySummandRecovery, `P.Consequences.S.SumProductProofArchitecture,
   `P.Consequences.C.ConditionalModesAndPredictionError,
   `P.Consequences.F.FiniteConditionalCrossEntropy]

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
  let teaching := ``ErdosSzemerediTeaching.labelledSumEntropyContractsOfTinySides
  let archive := ``w387988.w898504.archivedLabelledSumEntropyContractsOfTinySides
  checkImports env teachingModule (archiveModule :: originalHeavyModules)
  checkImports env archiveModule (teachingModule :: kernelModule :: sideModule :: logLossModule ::
    factorizationModule :: budgetModule :: originalHeavyModules)
  for (declaration, expected) in [(teaching, teachingModule), (archive, archiveModule)] do
    let some origin := env.getModuleIdx? expected
      | throwError "Missing separately compiled module {expected}"
    unless env.getModuleIdxFor? declaration == some origin do
      throwError "Unexpected origin of {declaration}; expected {expected}"
  checkProof env teaching [``ErdosSzemerediTeaching.labelledSumEntropyLeFiveAveragedCharges,
    ``ErdosSzemerediTeaching.confidentMissCostLeConditionalEntropy,
    ``ErdosSzemerediTeaching.diffuseFibreCostLeConditionalEntropy,
    ``ErdosSzemerediTeaching.confidentReserveChargeIsErrorCost,
    ``ErdosSzemerediTeaching.tinyEntropyChargesFitBudget,
    ``ErdosSzemerediTeaching.conditionalEntropyLeExpectedLogLoss]
  for declaration in [teaching, archive] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
