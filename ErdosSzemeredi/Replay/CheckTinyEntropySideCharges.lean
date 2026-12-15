import Lean
import ErdosSzemeredi.TinyEntropySideCharges
import ErdosSzemerediArchive.TinyEntropySideCharges

example : @ErdosSzemerediTeaching.sideConditionalProb =
    @w387988.w898504.archiveSideConditionalProb := rfl
example : @ErdosSzemerediTeaching.sideConditionalMode =
    @w387988.w898504.archiveSideConditionalMode := rfl
example : @ErdosSzemerediTeaching.sideConditionalDeficit =
    @w387988.w898504.archiveSideConditionalDeficit := rfl

example : (type_of% @ErdosSzemerediTeaching.confidentMissCostLeConditionalEntropy) =
    (type_of% @w387988.w898504.archiveConfidentMissCost) := rfl
example : (type_of% @ErdosSzemerediTeaching.diffuseFibreCostLeConditionalEntropy) =
    (type_of% @w387988.w898504.archiveDiffuseCost) := rfl
example : (type_of% @ErdosSzemerediTeaching.confidentReserveChargeIsErrorCost) =
    (type_of% @w387988.w898504.archiveReserveErrorCost) := rfl

open Lean Elab Command

private def archiveModule : Name := `ErdosSzemerediArchive.TinyEntropySideCharges

private def comparisonOnly : List Name :=
  [archiveModule, `P.Consequences.S.SmallEntropySummandRecovery,
   `P.Consequences.C.ConditionalModesAndPredictionError,
   `P.Consequences.F.FiniteConditionalCrossEntropy,
   `P.Consequences.S.SumProductProofArchitecture]

private def checkImports (env : Environment) (teachingModule : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teachingModule]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if comparisonOnly.contains current then
        throwError "Teaching import closure reaches a comparison-only module: {current}"
      let some i := env.getModuleIdx? current
        | throwError "No module index for teaching import {current}"
      let some data := env.header.moduleData[i.toNat]?
        | throwError "No import data for {current}"
      for imported in data.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

private def checkProof (env : Environment) (teaching : Name)
    (required : List Name) : CommandElabM Unit := do
  let excluded := comparisonOnly.filterMap env.getModuleIdx?
  let oldLogLoss := ``ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy.cond_entropy_le_cross_entropy
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if current == oldLogLoss then
        throwError "Unexpected use of the reversible log-loss theorem"
      if let some origin := env.getModuleIdxFor? current then
        if excluded.contains origin then
          throwError "Teaching proof uses a comparison-only declaration: {current}"
      let some info := env.find? current
        | throwError "No declaration while checking proof dependencies: {current}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for component in required do
    unless seen.contains component do
      throwError "Teaching proof {teaching} does not reach {component}"

run_cmd do
  let env ← getEnv
  let teachingModule := `ErdosSzemeredi.TinyEntropySideCharges
  let some teachingIdx := env.getModuleIdx? teachingModule
    | throwError "Missing the separate teaching module"
  let some archiveIdx := env.getModuleIdx? archiveModule
    | throwError "Missing the separate raw-archive module"
  let confident := ``ErdosSzemerediTeaching.confidentMissCostLeConditionalEntropy
  let diffuse := ``ErdosSzemerediTeaching.diffuseFibreCostLeConditionalEntropy
  let reserve := ``ErdosSzemerediTeaching.confidentReserveChargeIsErrorCost
  let expansion := ``ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy.cond_entropy_eq_sum_log_diff2
  let teaching :=
    [``ErdosSzemerediTeaching.sideConditionalProb, ``ErdosSzemerediTeaching.sideConditionalMode,
     ``ErdosSzemerediTeaching.sideConditionalDeficit, confident, diffuse, reserve]
  let archive :=
    [``w387988.w898504.archiveSideConditionalProb, ``w387988.w898504.archiveSideConditionalMode,
     ``w387988.w898504.archiveSideConditionalDeficit, ``w387988.w898504.archiveConfidentMissCost,
     ``w387988.w898504.archiveDiffuseCost, ``w387988.w898504.archiveReserveErrorCost]
  checkImports env teachingModule
  for declaration in teaching do
    unless env.getModuleIdxFor? declaration == some teachingIdx do
      throwError "Unexpected origin of teaching declaration {declaration}"
  for declaration in archive do
    unless env.getModuleIdxFor? declaration == some archiveIdx do
      throwError "Unexpected origin of archived declaration {declaration}"
  checkProof env confident [expansion]
  checkProof env diffuse [expansion]
  checkProof env reserve []
  for declaration in teaching ++ archive do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
