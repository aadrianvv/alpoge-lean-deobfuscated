import Lean
import ErdosSzemeredi.TinyEntropyBudget
import ErdosSzemerediArchive.TinyEntropyBudget

example : (type_of% @ErdosSzemerediTeaching.tinyEntropyChargesFitBudget) =
    (type_of% @w387988.w898504.archiveTinyEntropyBudget) := rfl

open Lean Elab Command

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

private def checkDependencies (env : Environment) (teaching : Name) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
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
  let teachingModule := `ErdosSzemeredi.TinyEntropyBudget
  let archiveModule := `ErdosSzemerediArchive.TinyEntropyBudget
  let teaching := ``ErdosSzemerediTeaching.tinyEntropyChargesFitBudget
  let archive := ``w387988.w898504.archiveTinyEntropyBudget
  let some teachingIdx := env.getModuleIdx? teachingModule
    | throwError "Missing the separate teaching module"
  let some archiveIdx := env.getModuleIdx? archiveModule
    | throwError "Missing the separate archive comparison module"
  unless env.getModuleIdxFor? teaching == some teachingIdx &&
      env.getModuleIdxFor? archive == some archiveIdx do
    throwError "Unexpected origin of a checked budget declaration"
  checkImports env teachingModule
  checkDependencies env teaching
  for declaration in [teaching, archive] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
