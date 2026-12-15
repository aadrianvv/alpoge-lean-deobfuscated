import Lean
import ErdosSzemeredi.TinyEntropyPrediction
import ErdosSzemerediArchive.TinyEntropyPrediction

-- Compare the score's value, not just its type.
example : @ErdosSzemerediTeaching.tinyEntropyPredictionScore =
    @w387988.w898504.archiveTinyEntropyScore := rfl

example : (type_of% @ErdosSzemerediTeaching.tinyEntropyScoreNonnegative) =
    (type_of% @w387988.w898504.archiveScoreNonnegative) := rfl

example : (type_of% @ErdosSzemerediTeaching.tinyEntropyScoreSumLeOne) =
    (type_of% @w387988.w898504.archiveScoreTotal) := rfl

example : (type_of% @ErdosSzemerediTeaching.tinyEntropyObservedScorePositive) =
    (type_of% @w387988.w898504.archiveObservedPositive) := rfl

example : (type_of% @ErdosSzemerediTeaching.tinyEntropyScoreLogLoss) =
    (type_of% @w387988.w898504.archiveScoreLogLoss) := rfl

open Lean Elab Command

private def archiveModule : Name := `ErdosSzemerediArchive.TinyEntropyPrediction

private def forbiddenRoot (moduleName : Name) : Bool :=
  ([`P, `Q, `R, `Statements, `ErdosSzemerediArchive] : List Name).contains moduleName.getRoot

private def checkImports (env : Environment) (teachingModule : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teachingModule]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if forbiddenRoot current then
        throwError "Teaching import closure reaches a source or comparison module: {current}"
      let some i := env.getModuleIdx? current
        | throwError "No module index for teaching import {current}"
      let some data := env.header.moduleData[i.toNat]?
        | throwError "No import data for {current}"
      for imported in data.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

private def checkDependencies (env : Environment) (declaration : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[declaration]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if let some origin := env.getModuleIdxFor? current then
        let some moduleName := env.allImportedModuleNames[origin.toNat]?
          | throwError "No module name for imported proof declaration {current}"
        if forbiddenRoot moduleName then
          throwError "Teaching proof uses a source or comparison declaration: {current}"
      let some info := env.find? current
        | throwError "No declaration while checking proof dependencies: {current}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency

run_cmd do
  let env ← getEnv
  let teachingModule := `ErdosSzemeredi.TinyEntropyPrediction
  let some teachingIndex := env.getModuleIdx? teachingModule
    | throwError "Missing the separate teaching module"
  let some archiveIndex := env.getModuleIdx? archiveModule
    | throwError "Missing the separate raw-archive module"
  let teaching :=
    [``ErdosSzemerediTeaching.tinyEntropyPredictionScore,
     ``ErdosSzemerediTeaching.tinyEntropyScoreNonnegative,
     ``ErdosSzemerediTeaching.tinyEntropyScoreSumLeOne,
     ``ErdosSzemerediTeaching.tinyEntropyObservedScorePositive,
     ``ErdosSzemerediTeaching.tinyEntropyScoreLogLoss]
  let archive :=
    [``w387988.w898504.archiveTinyEntropyScore,
     ``w387988.w898504.archiveScoreNonnegative,
     ``w387988.w898504.archiveScoreTotal,
     ``w387988.w898504.archiveObservedPositive,
     ``w387988.w898504.archiveScoreLogLoss]
  checkImports env teachingModule
  for declaration in teaching do
    unless env.getModuleIdxFor? declaration == some teachingIndex do
      throwError "Unexpected origin of teaching declaration {declaration}"
    checkDependencies env declaration
  for declaration in archive do
    unless env.getModuleIdxFor? declaration == some archiveIndex do
      throwError "Unexpected origin of archived declaration {declaration}"
  for declaration in teaching ++ archive do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
