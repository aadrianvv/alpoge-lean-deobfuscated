import P.Roth.P.PowerPeriodicityModuloSmallInteger
import PowerPeriod.FactorialPeriod
import Lean

/-!
Compare both theorem types in the project-03 P.M51177 teaching adaptation,
including the private natural-modulus lemma. The teaching module itself
imports only the shared specification.
-/

open ArithmeticCore.Roth2.Subspace2

-- The value of the specification comes from P.M82179, not a local replacement.
set_option smartUnfolding false in
example : FactorialPeriodPowerCongruence =
    (∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
      M ∣ q ^ (n + t * F.factorial) - q ^ n) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.P.PowerPeriodicityModuloSmallInteger
    | throwError "Missing the original P.M51177 reading module"
  let some teachingModule := env.getModuleIdx? `PowerPeriod.FactorialPeriod
    | throwError "Missing the P.M51177 teaching module"
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declarations : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.dvd_pow_mul_factorial_period,
      `PowerPeriodTeaching.smallNaturalModulusDividesFactoredDifference),
    (`ArithmeticCore.Roth2.Subspace2.pow_periodic_mod_bound,
      `PowerPeriodTeaching.factorialStepPreservesIntegerPowers)]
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
        throwError "The teaching proof depends on the P.M51177 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "Neither teaching theorem depends on a declaration from the P.M51177 reading module"
