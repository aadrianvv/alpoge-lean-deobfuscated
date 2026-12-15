import Lean
import Notes.SkolemResiduePeriodicity.Proof
import P.Roth.R.RecurrenceBoundFromRootCriterion

/-!
Compare the exact P.M50225 endpoint using the reversible reading edition.
The teaching proof uses its types from P.M75280, not its proof.
-/

open Lean Elab Command

set_option maxHeartbeats 32000000 in
set_option smartUnfolding false in
run_cmd do
  let env ← getEnv
  let sourceModule := `P.Roth.R.RecurrenceBoundFromRootCriterion
  let currentModule := `Notes.SkolemResiduePeriodicity.Proof
  let original := ``ArithmeticCore.Roth2.Subspace2.recurrence_bound_of_root_criterion
  let teaching := ``SkolemResiduePeriodicity.recurrenceZerosPeriodicOfRootCriterion
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Missing the P.M50225 reading module"
  let some currentIndex := env.getModuleIdx? currentModule
    | throwError "Missing the teaching proof module"
  unless env.getModuleIdxFor? original == some sourceIndex &&
      env.getModuleIdxFor? teaching == some currentIndex do
    throwError "Unexpected module origins for the original or teaching theorem"
  let old ← getConstInfo original
  let new ← getConstInfo teaching
  unless old.isTheorem && new.isTheorem do
    throwError "Expected two theorems"
  unless ← liftTermElabM (Lean.Meta.isDefEq old.type new.type) do
    throwError "P.M50225 comparison does not have the full original type"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [original, teaching, ``SkolemResiduePeriodicity.characteristicPolynomialMonicAndDegree,
      ``SkolemResiduePeriodicity.splittingFieldDegreeAtMostFactorial,
      ``SkolemResiduePeriodicity.generatesOfContainsSplittingRoots,
      ``SkolemResiduePeriodicity.integerZerosRepeatFromResidueCollapse] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms for {name}: {axioms}"
    logInfo m!"Compared/audited {name}: {axioms}"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some sourceIndex then
        throwError "Teaching proof used a constant from P.M50225: {name}"
      let some info := env.find? name
        | throwError "Missing declaration in dependency closure: {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "Exact original type, standard axioms, and no use of the P.M50225 proof module."
