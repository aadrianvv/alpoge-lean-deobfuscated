import P.Roth.R.RecurrenceBoundFromPowerSumEstimates
import SkolemZero.ExponentialZeroHeightBound
import Lean

/-!
Compare the exact P.M18667 theorem type and the values of the shared
coefficient, target bound, and logarithmic absorption premise.
-/

open ArithmeticCore.Roth2.Subspace2
open NumberField

set_option smartUnfolding false in
example (sumBound : ℕ → ℕ → ℕ → ℕ) (gapDenominator : ℕ → ℕ) (n e d : ℕ) :
    exponentialZeroBoundConstant sumBound gapDenominator n e d =
      2 * gapDenominator d * (2 * (n ^ 2 + 2) * (n + 1 + n * e) + maxConstantUpTo sumBound n d) +
        (gapDenominator d * (2 * (n ^ 2 + 2) * n * e)) ^ 2 := rfl

set_option smartUnfolding false in
example : LogarithmicInequalityBound =
    (∀ u a b : ℝ, 0 ≤ u → 0 ≤ b → u ≤ a + b * Real.log (u + 1) → u ≤ 2 * a + b ^ 2) := rfl

set_option smartUnfolding false in
example (bound : ℕ → ℕ → ℕ → ℕ) : ExponentialPolynomialZeroBounds bound =
    (∀ (n e d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
      ∀ (bases : Fin n → K) (polynomials : Fin n → Polynomial K),
        hasNondegenerateBases bases → (∀ i, (polynomials i).natDegree ≤ e) → ∀ index : ℤ,
          ∑ i, (polynomials i).eval (index : K) * bases i ^ index = 0 →
          (∃ i, (polynomials i).eval (index : K) ≠ 0) →
          (|index| : ℝ) ≤ bound n e d *
            (1 + exponentialPolynomialHeight e bases polynomials + Real.log |(discr K : ℝ)|)) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
set_option smartUnfolding false in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.R.RecurrenceBoundFromPowerSumEstimates
    | throwError "Missing the original P.M18667 reading module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.ExponentialZeroHeightBound
    | throwError "Missing the P.M18667 teaching module"
  let original := ``ArithmeticCore.Roth2.Subspace2.rec_bound_of_power_sum_estimates
  let teaching := ``SkolemZeroTeaching.exponentialZerosBoundedByPowerSumHeights
  unless env.getModuleIdxFor? original == some originalModule &&
      env.getModuleIdxFor? teaching == some teachingModule do
    throwError "Unexpected declaration origin: {original}, {teaching}"
  let oldInfo ← getConstInfo original
  let newInfo ← getConstInfo teaching
  unless oldInfo.isTheorem && newInfo.isTheorem do
    throwError "Expected theorems: {original}, {teaching}"
  let sameType ← liftTermElabM <| Lean.Meta.isDefEq oldInfo.type newInfo.type
  unless sameType do
    throwError "Full type mismatch: {original}, {teaching}"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let oldAxioms ← collectAxioms original
  let newAxioms ← collectAxioms teaching
  for (name, axioms) in [(original, oldAxioms), (teaching, newAxioms)] do
    let extra := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {name}: {extra}"
  logInfo m!"Compared {original} and {teaching}: original axioms {oldAxioms}, teaching axioms {newAxioms}"

  -- Follow proof bodies and types, not just import declarations.
  let mut seen : NameSet := {}
  let mut pending := #[teaching]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some originalModule then
        throwError "The teaching passage depends on the P.M18667 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "The teaching passage has no dependency on the P.M18667 reading module"
