import P.Roth.C.ClassificationProofPlanStatements

/-!
# From residue-class estimates to positivity algorithms

A class dichotomy consists of computable cutoffs and a guarantee for every class
satisfying a promise. Strengthening the promise does not change the cutoffs.
Two useful promises are automatic: a dominant degree of zero makes the dominant
expression independent of the evaluation point x, and order at most five bounds
the total multiplicity, hence also the dominant multiplicity.

Source · project-03 · P.M44675. Adapted teaching proof: the three declarations
retain their original types. The original, reversible reading draft remains at
`Edition/P/Roth/P/PositivityClassificationAssembly.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M44675 · lines 7–11 · adapted
theorem restrictClassDichotomy
    {weaker stronger : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (impliesWeaker : ∀ s bases polynomials, stronger s bases polynomials → weaker s bases polynomials)
    (weakerDichotomy : ClassDichotomyEffective2 weaker) :
    ClassDichotomyEffective2 stronger := by
  obtain ⟨lowerCutoff, upperCutoff, lowerComputable, upperComputable, dichotomy⟩ :=
    weakerDichotomy
  refine ⟨lowerCutoff, upperCutoff, lowerComputable, upperComputable, ?_⟩
  intro order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm nonempty strongerPromise
  have weakerPromise : weaker size bases polynomials :=
    impliesWeaker size bases polynomials strongerPromise
  exact dichotomy order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm nonempty weakerPromise

-- Project 03 · P.M44675 · lines 13–32 · adapted
theorem stableOrOscillatingOfDominantDegreeZero
    {size : ℕ} {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    (dominantDegreeZero : maximalDominantDegree bases polynomials = 0) :
    IsStableClass2 bases polynomials ∨ IsOscillatingClass2 bases polynomials := by
  by_cases negativeLeadingValue : ∃ m, dominantLead2 bases polynomials m < 0
  · exact Or.inr negativeLeadingValue
  · apply Or.inl
    have leadingNonnegative (m : ℕ) : 0 ≤ dominantLead2 bases polynomials m :=
      le_of_not_gt fun negative => negativeLeadingValue ⟨m, negative⟩
    have dominantPolynomialConstant (i : Fin size) (dominant : i ∈ maximalModulusIndices bases) :
        (polynomials i).natDegree = 0 := by
      have degreeLeMaximum : (polynomials i).natDegree ≤ maximalDominantDegree bases polynomials :=
        Finset.le_sup (f := fun i => (polynomials i).natDegree) dominant
      omega
    -- Every dominant polynomial evaluates to its constant coefficient, for every x.
    have dominantPartEqualsLeadingTerm (x : ℝ) (m : ℕ) :
        realDominantPart bases polynomials x m = dominantLead2 bases polynomials m := by
      unfold realDominantPart dominantLead2
      rw [dominantDegreeZero]
      congr 1
      refine Finset.sum_congr rfl fun i dominant => ?_
      rw [Polynomial.eval_eq_sum_range, dominantPolynomialConstant i dominant]
      simp
    -- Stability asks only for x above a cutoff; here the sign agrees for all x.
    refine ⟨0, fun x _ m => ?_⟩
    rw [dominantPartEqualsLeadingTerm]
    exact leadingNonnegative m

-- Project 03 · P.M44675 · lines 34–66 · adapted
theorem assemblePositivityClassification
    (exponentialIndependence : ExpPolyVanishingUnique)
    (classDecomposition : ClassFormDecompositionExists)
    (canonicalFromDecomposition : CanonicityFromUniqueness)
    (realDominantRoot : RealDominantRootExists)
    (complexDominantRoot : ComplexDominantRootExists)
    (smallMultiplicityFromRoots : CriticalCountFromCanonical)
    (effectiveSignThreshold : ComputableSignAgreementThreshold)
    (effectiveStableCutoff : StableThresholdEffective)
    (effectiveOscillationWindow : OscillatingWindowEffective)
    (effectiveCriticalNegativity : CriticalNegativeEffective)
    (assembleTameDichotomy : TameDichotomyAssembly)
    (decideFromDichotomy : DichotomyImpliesDecision)
    (validListGivesBoundedRecurrence : ListRecurrenceIsRecurrence) :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧
      PositivityStableOrOscillating2 ∧ DominantDegreeZeroDecisions ∧ PositivityTame2 ∧
        NonnegativityUpToOrderFive := by
  have canonicalClasses : ClassFormCanonical :=
    canonicalFromDecomposition exponentialIndependence classDecomposition
  have classFormsExist : ClassFormExists2 := by
    intro order height coefficients sequence recurrence residue residueInRange
    obtain ⟨size, bases, polynomials, classForm, _⟩ :=
      classDecomposition order height coefficients sequence recurrence residue residueInRange
    exact ⟨size, bases, polynomials, classForm⟩
  have multiplicityBound : ClassMultiplicityBound := by
    intro order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm
    exact (canonicalClasses order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm).1

  have smallMultiplicity : LowMultiplicityDichotomy :=
    smallMultiplicityFromRoots canonicalClasses realDominantRoot complexDominantRoot
  have tameDichotomy : ClassDichotomyEffective2 fun _ bases polynomials =>
      IsTameClass2 bases polynomials :=
    assembleTameDichotomy smallMultiplicity effectiveStableCutoff effectiveOscillationWindow
      effectiveCriticalNegativity
  have stableOrOscillatingDichotomy : ClassDichotomyEffective2 fun _ bases polynomials =>
      IsStableClass2 bases polynomials ∨ IsOscillatingClass2 bases polynomials :=
    restrictClassDichotomy (fun _ _ _ promise => promise.elim Or.inl fun oscillating =>
      Or.inr (Or.inl oscillating)) tameDichotomy
  have degreeZeroDichotomy : ClassDichotomyEffective2 fun _ bases polynomials =>
      maximalDominantDegree bases polynomials = 0 :=
    restrictClassDichotomy (fun _ _ _ degreeZero =>
      stableOrOscillatingOfDominantDegreeZero degreeZero) stableOrOscillatingDichotomy
  have tameDecisions := decideFromDichotomy _ tameDichotomy

  -- Order five needs no additional class promise: the dominant indices are
  -- a subset of all indices, and the total multiplicity is at most the order.
  have orderFiveDecisions : NonnegativityUpToOrderFive := by
    obtain ⟨positive, positiveComputable, positiveCorrect⟩ := tameDecisions.1
    obtain ⟨ultimatelyPositive, ultimateComputable, ultimateCorrect⟩ := tameDecisions.2
    refine ⟨positive, ultimatelyPositive, positiveComputable, ultimateComputable, ?_⟩
    intro coefficients initial validInput orderAtMostFive
    have everyNonemptyClassTame : AllNonemptyClassesSatisfy
        (fun _ bases polynomials => IsTameClass2 bases polynomials) coefficients.length
        (forwardListRecurrenceTerm coefficients initial) := by
      intro residue residueInRange size bases polynomials classForm _
      have totalMultiplicityLeOrder := (canonicalClasses _ _ _ _
        (validListGivesBoundedRecurrence coefficients initial validInput)
        residue residueInRange size bases polynomials classForm).1
      have dominantMultiplicityLeTotal : dominantMultiplicitySum bases polynomials ≤
          ∑ i, ((polynomials i).natDegree + 1) := by
        unfold dominantMultiplicitySum maximalModulusIndices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have dominantMultiplicityAtMostFive : dominantMultiplicitySum bases polynomials ≤ 5 :=
        dominantMultiplicityLeTotal.trans (totalMultiplicityLeOrder.trans orderAtMostFive)
      exact Or.inr (Or.inr (Or.inl dominantMultiplicityAtMostFive))
    exact ⟨positiveCorrect coefficients initial validInput everyNonemptyClassTame,
      ultimateCorrect coefficients initial validInput everyNonemptyClassTame⟩

  exact ⟨classFormsExist, multiplicityBound, effectiveSignThreshold,
    ⟨stableOrOscillatingDichotomy, decideFromDichotomy _ stableOrOscillatingDichotomy⟩,
    decideFromDichotomy _ degreeZeroDichotomy, ⟨tameDichotomy, tameDecisions⟩, orderFiveDecisions⟩

end SkolemPositivityTeaching
