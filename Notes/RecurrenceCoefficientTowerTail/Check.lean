import Notes.RecurrenceCoefficientTowerTail.Proof
import Lean

open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open RecurrenceCoefficientTowerTeaching

/-!
The stock check tests the full numeric contracts and proof dependence without
importing the substantial old endpoint. The companion authenticated replay
compares the original bodies at the literal default K39 coefficient.
-/

set_option smartUnfolding false in
example : (type_of% @zeroParameterBelowTower) =
    (∀ {Q : ℕ → ℕ → ℕ → ℕ},
      (∀ {y n d t : ℕ}, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 0 y 0 t →
        ImportedBelow 4 y 380 (Q n d t)) →
      ∀ {y n d : ℕ}, 20 ≤ y → n ≤ y → d ≤ y →
        ImportedBelow 4 y 400 (kappa40_2 Q n d 0)) := rfl

set_option smartUnfolding false in
example : (type_of% @recurrenceCoefficientBelowTower) =
    (∀ {Q : ℕ → ℕ → ℕ → ℕ}, Kappa39Envelope Q →
      ∀ {y n d : ℕ} {e : ℕ}, 20 ≤ y → n ≤ y → e ≤ y → d ≤ y →
        ImportedBelow 4 y 420
          (exponentialZeroBoundConstant (kappa40_2 Q) heightGapDenominator n e d)) := rfl

set_option smartUnfolding false in
example : (type_of% @recurrenceCoefficientLeExplicitTower) =
    (∀ {Q : ℕ → ℕ → ℕ → ℕ}, Kappa39Envelope Q → ∀ n e d : ℕ,
      exponentialZeroBoundConstant (kappa40_2 Q) heightGapDenominator n e d ≤
        2 ^ 2 ^ StatementData.expTower 4 (n + e + d + 440)) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required := [``zeroParameterBelowTower, `RecurrenceCoefficientTowerTeaching.heightGapDenominatorBelow,
    `RecurrenceCoefficientTowerTeaching.prefixMaximumBelow, ``recurrenceCoefficientBelowTower,
    ``recurrenceCoefficientLeExplicitTower]
  for decl in [``zeroParameterBelowTower, ``recurrenceCoefficientBelowTower,
      ``recurrenceCoefficientLeExplicitTower] do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := [`ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_kappa40_zero_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_rec_bound_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.rec_bound_le_explicit,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_kappa39_below,
    `ArithmeticCore.Roth2.Subspace2.default_rec_bound_valid,
    `ArithmeticCore.Roth2.Subspace2.explicit_rec_bound_valid]
  let env ← getEnv
  if env.allImportedModuleNames.contains `P.Roth.E.ExplicitSubspaceTowerBound then
    throwError "Unnecessary dependency on the old explicit-subspace endpoint"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``recurrenceCoefficientLeExplicitTower]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Unexpected use of {name}"
      let inside := match env.getModuleIdxFor? name with
        | none => true
        | some idx =>
          let owner := env.allImportedModuleNames[idx.toNat]!
          (`P).isPrefixOf owner || (`Statements).isPrefixOf owner ||
            (`Notes.RecurrenceCoefficientTowerTail).isPrefixOf owner
      if inside then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for stage in required do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Missing the actual new stage {stage}"
  logInfo "Three exact numeric contracts, standard axioms, earlier K39 envelope still explicit"
