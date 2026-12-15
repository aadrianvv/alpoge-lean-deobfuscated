import Statements.SkolemPositivity
import SkolemPositivity.CoefficientIndependence
import SkolemPositivity.ClassFormDecomposition
import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.EffectiveAlgebraicData
import SkolemPositivity.RealDominantRoot
import SkolemPositivity.DominantMultiplicityParity
import SkolemPositivity.EffectiveSignThreshold
import SkolemPositivity.OscillatingNegativityWindows
import SkolemPositivity.EffectiveStableCutoff
import SkolemPositivity.CriticalClassParameterBounds
import SkolemPositivity.CountSixNegativity
import SkolemPositivity.DecisionsFromClassWindows
import SkolemPositivity.ClassificationAssembly
import SkolemPositivity.SimpleRecurrences
import SkolemPositivity.ListToBoundedRecurrence
import SkolemPositivity.ComplexDominantRoot

/-!
# The ten conclusions of Skolem Positivity

This adaptation follows project 03, P.M19548 lines 11–18, P.M40932 lines 11–31
and Statements.SkolemPositivityProved lines 55–65. The last three conclusions
apply the dominant-degree-zero procedures to simple recurrence inputs. The
retained proof-library calls are named where they enter. The two computable
arithmetic bounds remain explicit here. The unconditional wrapper in
`PublishedStatement.lean` supplies both from their original proved lemmas.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2

/-- The order-five theorem and the three promised decision procedures share the
same class-form and sign estimates. -/
theorem classificationFromTranslatedProofs
    (infinitePlaceBounds : ComputableInfinitePlaceSumBounds)
    (discriminantBounds : ComputableGeneratorDiscriminantBounds) :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧
      PositivityStableOrOscillating2 ∧ DominantDegreeZeroDecisions ∧ PositivityTame2 ∧
        NonnegativityUpToOrderFive := by
  have coefficientsIndependent : ExpPolyVanishingUnique :=
    complexExponentialPolynomialsIndependent
  have classForms : ClassFormDecompositionExists := existsClassFormDecomposition
  have canonicalClasses : ClassFormCanonical :=
    classFormCanonicalOfUniqueness coefficientsIndependent classForms
  -- P.M59894 constructs the bounded number-field representation and its effective bound.
  have boundedNumberFieldData : AlgebraicDataBoundEffective := effectiveAlgebraicClassDataBound
  have signAgreement : ComputableSignAgreementThreshold :=
    computableSignAgreementFromArithmetic infinitePlaceBounds discriminantBounds
      canonicalClasses boundedNumberFieldData
  have negativeLeadingWindow : OscillatingWindowEffective :=
    effectiveOscillatingWindow coefficientsIndependent canonicalClasses boundedNumberFieldData
      signAgreement
  have criticalNegativity : CriticalNegativeEffective :=
    computableNegativeWitnessOfCountSix signAgreement negativeLeadingWindow
      computableMultiplicitySixParameters
  -- P.M96673 finds a second top-degree base distinct from the positive real one.
  have complexDominantRoot : ComplexDominantRootExists :=
    complexDominantRootExistsFromCanonicity canonicalClasses
  exact assemblePositivityClassification coefficientsIndependent classForms
    classFormCanonicalOfUniqueness realDominantRootExistsViaCesaro complexDominantRoot
    lowMultiplicityDichotomyFromCanonical signAgreement
    (computableStableCutoffFromSharedEstimates coefficientsIndependent canonicalClasses
      boundedNumberFieldData signAgreement)
    negativeLeadingWindow criticalNegativity assembleTameClassDichotomy
    decideNonnegativityFromClassWindows boundedRecurrenceFromValidLists

-- Project 03 · P.M30657 · lines 80–85 · adapted
/-- The global test includes the initial terms. -/
theorem globalNonnegativityOnSimpleInputs
    (degreeZero : DominantDegreeZeroDecisions) :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ m, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨test, computableTest, correct⟩ := degreeZero.1
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZeroPromise⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZeroPromise

-- Project 03 · P.M30657 · lines 87–92 · adapted
/-- The eventual test allows finitely many negative terms. -/
theorem eventualNonnegativityOnSimpleInputs
    (degreeZero : DominantDegreeZeroDecisions) :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨test, computableTest, correct⟩ := degreeZero.2
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZeroPromise⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZeroPromise

/-- The teaching layer concludes the published proposition once the two
computable arithmetic bounds are supplied. The unconditional entry supplies
both from the archive, with no new axioms or hypotheses in its statement. -/
theorem skolemPositivityFromArithmetic
    (infinitePlaceBounds : ComputableInfinitePlaceSumBounds)
    (discriminantBounds : ComputableGeneratorDiscriminantBounds) : SkolemPositivity.Statement := by
  obtain ⟨classForms, multiplicity, sign, stableOrOscillating, degreeZero, tame, orderFive⟩ :=
    classificationFromTranslatedProofs infinitePlaceBounds discriminantBounds
  exact ⟨classForms, multiplicity, sign, stableOrOscillating, tame, degreeZero, orderFive,
    simpleInputGivesDegreeZeroPromise,
    globalNonnegativityOnSimpleInputs degreeZero,
    eventualNonnegativityOnSimpleInputs degreeZero⟩

end SkolemPositivityTeaching
