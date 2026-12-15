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
retained proof-library calls are named where they enter.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2

/-- The order-five theorem and the three promised decision procedures share the
same class-form and sign estimates. -/
theorem classificationFromTranslatedProofs :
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
    computableSignAgreement canonicalClasses boundedNumberFieldData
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
    lowMultiplicityDichotomyFromCanonical signAgreement existsComputableStableCutoff
    negativeLeadingWindow criticalNegativity assembleTameClassDichotomy
    decideNonnegativityFromClassWindows boundedRecurrenceFromValidLists

-- Project 03 · P.M30657 · lines 80–85 · adapted
/-- The global test includes the initial terms. -/
theorem globalNonnegativityOnSimpleInputs :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ m, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨_, _, _, _, degreeZero, _, _⟩ := classificationFromTranslatedProofs
  obtain ⟨test, computableTest, correct⟩ := degreeZero.1
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZeroPromise⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZeroPromise

-- Project 03 · P.M30657 · lines 87–92 · adapted
/-- The eventual test allows finitely many negative terms. -/
theorem eventualNonnegativityOnSimpleInputs :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨_, _, _, _, degreeZero, _, _⟩ := classificationFromTranslatedProofs
  obtain ⟨test, computableTest, correct⟩ := degreeZero.2
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZeroPromise⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZeroPromise

/-- The teaching proof concludes the published proposition without an added input. -/
theorem skolemPositivity : SkolemPositivity.Statement := by
  obtain ⟨classForms, multiplicity, sign, stableOrOscillating, degreeZero, tame, orderFive⟩ :=
    classificationFromTranslatedProofs
  exact ⟨classForms, multiplicity, sign, stableOrOscillating, tame, degreeZero, orderFive,
    simpleInputGivesDegreeZeroPromise, globalNonnegativityOnSimpleInputs,
    eventualNonnegativityOnSimpleInputs⟩

end SkolemPositivityTeaching
