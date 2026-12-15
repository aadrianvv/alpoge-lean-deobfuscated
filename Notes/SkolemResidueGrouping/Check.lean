import Notes.SkolemResidueGrouping.Proof
import P.Roth.R.RecurrenceZeroIndexAssembly
import Lean

example : (type_of% @SkolemZeroTeaching.recurrenceZeroCollapsesWithinResidue) =
    (type_of% @ArithmeticCore.Roth2.Subspace2.recurrence_zero_bound_of_inputs) := rfl
example : SkolemClassIndexCutoffData.ExponentialPolynomialZeroBounds =
    ArithmeticCore.Roth2.Subspace2.ExponentialPolynomialZeroBounds := rfl
example : CubicDiscriminantTeaching.GeneratorDiscriminantBounds =
    ArithmeticCore.Roth2.Subspace2.GeneratorDiscriminantBounds := rfl
example : SkolemClassIndexCutoffData.zeroThreshold =
    ArithmeticCore.Roth2.Subspace2.zeroThreshold := rfl
example : SkolemClassIndexCutoffData.levelBound =
    ArithmeticCore.Roth2.Subspace2.levelBound := rfl

open Lean Elab Command

private def adapterModule : Name := `Notes.SkolemResidueGrouping.Proof
private def comparisonModule : Name := `P.Roth.R.RecurrenceZeroIndexAssembly
private def cutoffModule : Name := `Notes.SkolemClassIndexCutoff.Proof
private def torsionModule : Name := `P.Roth.N.NumberFieldTorsionOrderBound

-- These downstream assemblies may not enter the proof as a shortcut.
private def excludedModules : List Name :=
  [comparisonModule, `P.Roth.R.RecurrenceZeroBoundInduction,
    `P.Roth.R.RecurrenceZeroBoundAssembly, `P.Roth.R.RecurrenceZeroFromRootFacts]

private def checkImports (env : Environment) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[adapterModule]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if excludedModules.contains current then
        throwError "Unexpected original assembly in the teaching imports: {current}"
      let some i := env.getModuleIdx? current
        | throwError "Missing module index for {current}"
      let some data := env.header.moduleData[i.toNat]?
        | throwError "Missing import data for {current}"
      for imported in data.imports do
        unless seen.contains imported.module do
          pending := pending.push imported.module

private def checkProof (env : Environment) (proof : Name) (required : List Name) : CommandElabM Unit := do
  let excluded := excludedModules.filterMap env.getModuleIdx?
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[proof]
  while !pending.isEmpty do
    let current := pending.back!
    pending := pending.pop
    unless seen.contains current do
      seen := seen.insert current
      if let some origin := env.getModuleIdxFor? current then
        if excluded.contains origin then
          throwError "The teaching proof uses an original assembly declaration: {current}"
      let some info := env.find? current
        | throwError "Missing declaration while checking proof dependencies: {current}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  for component in required do
    unless seen.contains component do
      throwError "The grouping adapter does not reach {component}"

run_cmd do
  let env ← getEnv
  let adapter := ``SkolemZeroTeaching.recurrenceZeroCollapsesWithinResidue
  let comparison := ``ArithmeticCore.Roth2.Subspace2.recurrence_zero_bound_of_inputs
  let cutoff := ``SkolemZeroTeaching.lateZeroImpossibleForNonemptyGroupedForm
  let torsion := ``ArithmeticCore.Roth2.Subspace2.exists_bounded_torsion_exponent
  checkImports env
  for (declaration, expected) in [(adapter, adapterModule), (comparison, comparisonModule),
      (cutoff, cutoffModule), (torsion, torsionModule)] do
    let some origin := env.getModuleIdx? expected
      | throwError "Missing separate proof module {expected}"
    unless env.getModuleIdxFor? declaration == some origin && (← getConstInfo declaration).isTheorem do
      throwError "Unexpected origin or kind for {declaration}"
  checkProof env adapter [cutoff, torsion]
  for declaration in [adapter, comparison, cutoff, torsion] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun axiomName =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"
    logInfo m!"Checked {declaration}: axioms {axioms}"
