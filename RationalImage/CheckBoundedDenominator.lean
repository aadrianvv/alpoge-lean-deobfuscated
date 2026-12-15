import P.Roth.I.IntegralLinearSystemScaledSolution
import RationalImage.BoundedDenominator
import Lean

/-!
Compare the exact statement, determinant bound definition, and all three
theorem types in the project-03 P.M10051 adaptation.
-/

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example (rows height : ℕ) :
    minorDeterminantBound rows height = rows.factorial * (height + 1) ^ rows := rfl

set_option smartUnfolding false in
example : BoundedRationalImageDenominator =
    (∀ (rows columns height : ℕ) (entries : Fin rows → Fin columns → ℤ),
      (∀ r d, |entries r d| ≤ height) →
      ∃ multiplier : ℤ, multiplier ≠ 0 ∧ |multiplier| ≤ minorDeterminantBound rows height ∧
        ∀ (target : Fin rows → ℤ) (targetHeight : ℕ), (∀ r, |target r| ≤ targetHeight) →
          (∃ coordinates : Fin columns → ℚ,
            ∀ r, (target r : ℚ) = ∑ d, (entries r d : ℚ) * coordinates d) →
          ∃ solution : Fin columns → ℤ,
            (∀ r, ∑ d, entries r d * solution d = multiplier * target r) ∧
              ∀ d, |solution d| ≤ rows * minorDeterminantBound rows height * targetHeight) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.I.IntegralLinearSystemScaledSolution
    | throwError "Missing the original P.M10051 reading module"
  let some teachingModule := env.getModuleIdx? `RationalImage.BoundedDenominator
    | throwError "Missing the P.M10051 teaching module"
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declarations : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.minor_det_abs_le_bound, `RationalImageTeaching.determinantOfBoundedMinor),
    (`ArithmeticCore.Roth2.Subspace2.exists_nonsingular_minor_spanning_columns,
      `RationalImageTeaching.nonsingularMinorWithSpanningColumns),
    (`ArithmeticCore.Roth2.Subspace2.scaled_integral_solution_bound,
      `RationalImageTeaching.clearRationalColumnSpanDenominators)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut teachingDecls : Array Name := #[]
  for (oldVisible, newVisible) in declarations do
    let original := (privateNames.find? oldVisible).getD oldVisible
    let teaching := (privateNames.find? newVisible).getD newVisible
    unless env.getModuleIdxFor? original == some originalModule &&
        env.getModuleIdxFor? teaching == some teachingModule do
      throwError "Unexpected declaration origin: {oldVisible}, {newVisible}"
    let oldInfo ← getConstInfo original
    let newInfo ← getConstInfo teaching
    unless oldInfo.isTheorem && newInfo.isTheorem do
      throwError "Expected theorems: {oldVisible}, {newVisible}"
    let sameType ← liftTermElabM <| Lean.Meta.isDefEq oldInfo.type newInfo.type
    unless sameType do
      throwError "Full type mismatch: {oldVisible}, {newVisible}"
    let oldAxioms ← collectAxioms original
    let newAxioms ← collectAxioms teaching
    for (name, axioms) in [(oldVisible, oldAxioms), (newVisible, newAxioms)] do
      let extra := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
      unless extra.isEmpty do
        throwError "Unexpected axioms in {name}: {extra}"
    logInfo m!"Compared {oldVisible} and {newVisible}: original axioms {oldAxioms}, teaching axioms {newAxioms}"
    teachingDecls := teachingDecls.push teaching

  -- Follow proof bodies and types, not just import declarations.
  let mut seen : NameSet := {}
  let mut pending := teachingDecls
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some originalModule then
        throwError "The teaching passage depends on the P.M10051 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "The teaching passage has no dependency on the P.M10051 reading module"
