import Notes.RecurrenceCoefficientTowerTail.Assembly
import Lean

open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open FixedProximityTowerTeaching RecurrenceCoefficientTowerTeaching

/-!
The stock check inspects the full numeric proposition, not just
a named predicate or the final right-hand-side tower. The separate legacy
replay checks the literal fixed kernel against authenticated original bodies.
-/

private def referenceK39 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  exceptionalSubspaceThreshold
    (wedgeHeightBoundConstant G secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor))
    secondMinkowskiConstant (wedgeRigidityConstant secondMinkowskiConstant) (fun _ _ _ => 0)
    integralPointScalingConstant n (n + 1) d t

private def referenceCoefficient (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ :=
  let denominator := 2 * d * (d * (2 * 6 ^ d + 1) ^ (d + 1) + 1)
  let prefixCutoff := (Finset.range n).sup fun k => referenceK39 G k d ((0 + 1) * (k.choose 2 + 1)) + 2 * k * k
  let factor := 2 * (n ^ 2 + 2)
  2 * denominator * (factor * (n + 1 + n * e) + prefixCutoff) + (denominator * (factor * n * e)) ^ 2

set_option smartUnfolding false in
example : (type_of% @wedgeCoefficientBelowTower) =
    (∀ {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}, Kappa30Envelope G →
      ∀ {y n d s u : ℕ}, 20 ≤ y → n ≤ y → d ≤ y →
        ImportedBelow 0 y 10 s → ImportedBelow 0 y 20 u →
        ImportedBelow 4 y 370 (wedgeHeightBoundConstant G secondMinkowskiConstant
          (reducedBasisConstant integralApproximationDegreeFactor) n (n + 1) d s u)) := rfl

set_option smartUnfolding false in
example : (type_of% @proximityCoefficientBelowTower) =
    (∀ {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}, Kappa30Envelope G →
      ∀ {y n d t : ℕ}, 20 ≤ y → n ≤ y → d ≤ y → ImportedBelow 0 y 0 t →
        ImportedBelow 4 y 380 (referenceK39 G n d t)) := rfl

set_option smartUnfolding false in
example : (type_of% @zeroParameterBelowTower) =
    (∀ {Q : ℕ → ℕ → ℕ → ℕ}, Kappa39Envelope Q →
      ∀ {y n d : ℕ}, 20 ≤ y → n ≤ y → d ≤ y →
        ImportedBelow 4 y 400 (Q n d ((0 + 1) * (n.choose 2 + 1)) + 2 * n * n)) := rfl

set_option smartUnfolding false in
example : (type_of% @recurrenceCoefficientBelowTower) =
    (∀ {Q : ℕ → ℕ → ℕ → ℕ}, Kappa39Envelope Q →
      ∀ {y n d : ℕ} {e : ℕ}, 20 ≤ y → n ≤ y → e ≤ y → d ≤ y →
        ImportedBelow 4 y 420
          (exponentialZeroBoundConstant (kappa40_2 Q) heightGapDenominator n e d)) := rfl

set_option smartUnfolding false in
example : (type_of% @recurrenceCoefficientLeTowerOfKappa30) =
    (∀ {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ},
      (∀ {y N q d t u : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q →
        ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t → ImportedBelow 0 y 0 u →
        ImportedBelow 4 y 340 (G N q d t u)) →
      ∀ n e d : ℕ, referenceCoefficient G n e d ≤ 2 ^ 2 ^ StatementData.expTower 4 (n + e + d + 440)) := rfl

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required := [`FixedProximityTowerTeaching.wedgeSummandBelow,
    `FixedProximityTowerTeaching.wedgeSumBelow, ``wedgeCoefficientBelowTower,
    ``proximityCoefficientBelowTower, ``proximityEnvelopeOfKappa30,
    `RecurrenceCoefficientTowerTeaching.heightGapDenominatorBelow,
    `RecurrenceCoefficientTowerTeaching.prefixMaximumBelow, ``zeroParameterBelowTower,
    ``recurrenceCoefficientBelowTower, ``recurrenceCoefficientLeExplicitTower,
    ``recurrenceCoefficientLeTowerOfKappa30]
  for decl in [``wedgeCoefficientBelowTower, ``proximityCoefficientBelowTower,
      ``recurrenceCoefficientLeExplicitTower, ``recurrenceCoefficientLeTowerOfKappa30] do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := [`ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_kappa30_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.kappa37_succ_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_kappa39_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_kappa40_zero_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.default_rec_bound_below,
    `ArithmeticCore.Roth2.Subspace2.ExponentialSums.rec_bound_le_explicit,
    `ArithmeticCore.Roth2.Subspace2.default_kappa30_valid,
    `ArithmeticCore.Roth2.Subspace2.default_kappa39_valid,
    `ArithmeticCore.Roth2.Subspace2.default_rec_bound_valid,
    `ArithmeticCore.Roth2.Subspace2.explicit_rec_bound_valid]
  let env ← getEnv
  if env.allImportedModuleNames.contains `P.Roth.E.ExplicitSubspaceTowerBound then
    throwError "Unnecessary dependency on the old explicit-subspace endpoint"
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``recurrenceCoefficientLeTowerOfKappa30]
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
  logInfo "Literal coefficient shape at the exact 340-envelope boundary; new K37, K39 and K40 proof stages"
