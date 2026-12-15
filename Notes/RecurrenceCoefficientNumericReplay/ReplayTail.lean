namespace CompleteNumericalTowerAudit
open ArithmeticCore ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.Roth2.Subspace2.ExponentialSums
open FixedK30TowerTeaching FixedProximityTowerTeaching RecurrenceCoefficientTowerTeaching
open AuxiliaryCostTowerTeaching RelationSizeTowerTeaching

private theorem archivePresentationTerms {y N q d t u : ℕ} (hy : 20 ≤ y)
    (hN : ImportedBelow 0 y 0 N) (hq : ImportedBelow 0 y 0 q) (hd : ImportedBelow 0 y 0 d)
    (ht : ImportedBelow 0 y 0 t) (hu : ImportedBelow 0 y 0 u) :
    PresentationTermsBelow y N q d t u where
  wittLength := kappa10_below hy hN hq ht
  rank := kappa5_below hy hN ht
  heightParameter := kappa11_below hy hN hq hd ht
  relationDegree := kappa12_below hy hN hq hd ht
  denominator := kappa13_below hy hN hq hd ht
  maxWeight := kappa15_below hy hN hq ht
  degreeProduct := kappa14_below hy hN hq hd ht
  importedOrder := kappa16_below hy hN hq hd ht
  degreeIncrement := kappa17_below hy hN hq hd ht hu
  finalDegree := kappa18_below hy hN hq hd ht hu (j := d + 1) le_rfl
  finalSlot := kappa19_succ_below hy hN hq hd ht hu
  heightCap := kappa21_below hy hN hq hd ht
  controlCount := kappa20_below hy hN hq ht

private theorem archiveAuxiliarySlots : AuxiliarySlotEnvelopes where
  rank := @kappa5_below
  approximationDenominator := @kappa13_below
  maximumWeight := @kappa15_below
  controlSlots := @kappa20_below

private theorem archivePrimeGrowth : PrimeThresholdEnvelope PolyBounds2.exponentialBound :=
  fun {_ _ _} room input => PolyBounds2.imported_below_succ_default room input

set_option smartUnfolding false in
example : normalHeightKernel totalSize compositeKappa PolyBounds2.exponentialBound = defaultKappa30 := rfl

theorem readableSize : RelationSizeEnvelope totalSize :=
  relationSizeEnvelopeOfFields archivePresentationTerms

theorem readableAuxiliary : AuxiliaryCostEnvelope compositeKappa :=
  auxiliaryCostBelowTower archiveAuxiliarySlots

theorem readableK30 : Kappa30Envelope defaultKappa30 :=
  normalHeightKernelBelowTower readableSize readableAuxiliary archivePrimeGrowth

private def actualK39 : ℕ → ℕ → ℕ → ℕ :=
  importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant

theorem readableWedge {y n d s u : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y)
    (hs : ImportedBelow 0 y 10 s) (hu : ImportedBelow 0 y 20 u) :
    ImportedBelow 4 y 370 (wedgeHeightBoundConstant defaultKappa30 secondMinkowskiConstant
      (reducedBasisConstant integralApproximationDegreeFactor) n (n + 1) d s u) :=
  wedgeCoefficientBelowTower readableK30 hy hn hd hs hu

theorem readableK39 {y n d t : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y)
    (ht : ImportedBelow 0 y 0 t) : ImportedBelow 4 y 380 (actualK39 n d t) :=
  proximityCoefficientBelowTower readableK30 hy hn hd ht

theorem readableK40Zero {y n d : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 400 (kappa40_2 actualK39 n d 0) :=
  zeroParameterBelowTower (proximityEnvelopeOfKappa30 readableK30) hy hn hd

theorem readableK40Tail {y n d : ℕ} {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y)
    (he : e ≤ y) (hd : d ≤ y) : ImportedBelow 4 y 420
      (exponentialZeroBoundConstant (kappa40_2 actualK39) heightGapDenominator n e d) :=
  recurrenceCoefficientBelowTower (proximityEnvelopeOfKappa30 readableK30) hy hn he hd

theorem readableExactRecurrenceCoefficient (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 actualK39) heightGapDenominator n e d ≤
      explicitRecBound n e d :=
  recurrenceCoefficientLeTowerOfKappa30 readableK30 n e d

set_option smartUnfolding false in
example : (type_of% @readableSize) = (type_of% @kappa22_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableAuxiliary) = (type_of% @kappa28_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK30) = (type_of% @default_kappa30_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableWedge) = (type_of% @kappa37_succ_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK39) = (type_of% @default_kappa39_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK40Zero) = (type_of% @default_kappa40_zero_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK40Tail) = (type_of% @default_rec_bound_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableExactRecurrenceCoefficient) = (type_of% @rec_bound_le_explicit) := rfl

#print axioms readableSize
#print axioms kappa22_below
#print axioms readableExactRecurrenceCoefficient
#print axioms rec_bound_le_explicit

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let legacy := [``kappa22_below, ``kappa28_below, ``default_kappa30_below, ``kappa37_succ_below,
    ``default_kappa39_below, ``default_kappa40_zero_below, ``default_rec_bound_below, ``rec_bound_le_explicit]
  let teaching := [``readableSize, ``readableAuxiliary, ``readableK30, ``readableWedge,
    ``readableK39, ``readableK40Zero, ``readableK40Tail, ``readableExactRecurrenceCoefficient]
  for decl in legacy ++ teaching do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := legacy ++ [`ArithmeticCore.Roth2.Subspace2.default_kappa30_valid,
    `ArithmeticCore.Roth2.Subspace2.explicit_rec_bound_valid]
  let required := [``kappa18_below, ``kappa19_succ_below,
    `RelationSizeTowerTeaching.presentationShapeBelow, `RelationSizeTowerTeaching.degreeTrajectoryBelow,
    `RelationSizeTowerTeaching.finalControlBelow, ``presentationSizeBelowTower,
    ``auxiliaryCostBelowTower, ``normalHeightKernelBelowTower, ``wedgeCoefficientBelowTower,
    ``proximityCoefficientBelowTower, ``zeroParameterBelowTower,
    ``recurrenceCoefficientBelowTower, ``recurrenceCoefficientLeTowerOfKappa30]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``readableExactRecurrenceCoefficient]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Unexpected use of {name}"
      if (env.getModuleIdxFor? name).isNone then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for stage in required do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Missing the actual new stage {stage}"
  logInfo "Exact original size and eight numerical stages at the literal fixed kernel; no supplied final premise"

end CompleteNumericalTowerAudit
