import Lean
import ErdosSzemeredi.CoupledSeparation
import P.Consequences.C.CoupledSeparationWithLargeProductFibres

/-- Includes the strict κ inequality in the hypothesis, the weak κ/4
inequality in the conclusion, and every state and nonemptiness hypothesis. -/
example :
    (type_of% @ErdosSzemerediTeaching.coupledSeparationWithLargeFibre) =
      (type_of% @ArithmeticResults.SumProduct2.LargeFibreSeparation.coupled_separation_large_fibre_bound) :=
  rfl

open Lean Elab Command

private def originalModule : Name := `P.Consequences.C.CoupledSeparationWithLargeProductFibres

private def comparisonOnly : List Name :=
  [originalModule, `P.Consequences.R.ResiduePredictionCopyBound,
   `P.Consequences.E.EntropyLawsAndCouplingMarginals,
   `P.Consequences.C.ConditionalCopyFibreCounting,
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
        throwError "Teaching import closure reaches the comparison-only module {current}"
      let some index := env.getModuleIdx? current
        | throwError "Missing teaching import in the loaded environment: {current}"
      let some data := env.header.moduleData[index.toNat]?
        | throwError "Missing import data for {current}"
      for imported in data.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

private def checkDependencies (env : Environment) (teaching : Name) : CommandElabM Unit := do
  let excludedIndices := comparisonOnly.filterMap env.getModuleIdx?
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if let some origin := env.getModuleIdxFor? current then
        if excludedIndices.contains origin then
          throwError "Teaching proof depends on the comparison-only declaration {current}"
      let some info := env.find? current
        | throwError "Missing declaration while checking proof dependencies: {current}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for component in [``ErdosSzemerediTeaching.firstMarginalOfConditionalCopies,
      ``ErdosSzemerediTeaching.copyProbabilityLeTwiceOfHalfDenseTags] do
    unless seen.contains component do
      throwError "Teaching proof does not use its teaching component {component}"

run_cmd do
  let env ← getEnv
  let teaching := ``ErdosSzemerediTeaching.coupledSeparationWithLargeFibre
  let original := ``ArithmeticResults.SumProduct2.LargeFibreSeparation.coupled_separation_large_fibre_bound
  unless (← getConstInfo teaching).isTheorem && (← getConstInfo original).isTheorem do
    throwError "Expected two theorems"
  let some originalIndex := env.getModuleIdx? originalModule
    | throwError "Missing projected source module"
  unless env.getModuleIdxFor? original == some originalIndex do
    throwError "Unexpected origin of the original theorem"
  let some teachingIndex := env.getModuleIdxFor? teaching
    | throwError "Expected a separately imported teaching proof"
  let some teachingModule := env.allImportedModuleNames[teachingIndex.toNat]?
    | throwError "Missing origin of the teaching theorem"
  checkImports env teachingModule
  checkDependencies env teaching
  for theoremName in [teaching, original] do
    let axioms ← collectAxioms theoremName
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {theoremName}: {unexpected}"
    logInfo m!"Checked {theoremName}: axioms {axioms}"
