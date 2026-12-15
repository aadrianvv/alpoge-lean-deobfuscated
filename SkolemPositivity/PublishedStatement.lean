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
import P.Roth.C.ComplexDominantRootExistence

/-!
# The ten conclusions of Skolem Positivity

This adaptation follows project 03, P.M19548 lines 11–18, P.M40932 lines 11–31
and Statements.SkolemPositivityProved lines 43–54. The last three conclusions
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
  -- P.M59894 supplies the bounded number-field representation and its effective bound.
  have boundedNumberFieldData : AlgebraicDataBoundEffective := effectiveAlgebraicClassDataBound
  have signAgreement : ComputableSignAgreementThreshold :=
    computableSignAgreement canonicalClasses boundedNumberFieldData
  have negativeLeadingWindow : OscillatingWindowEffective :=
    effectiveOscillatingWindow coefficientsIndependent canonicalClasses boundedNumberFieldData
      signAgreement
  have criticalNegativity : CriticalNegativeEffective :=
    computableNegativeWitnessOfCountSix signAgreement negativeLeadingWindow
      computableMultiplicitySixParameters
  -- P.M96673 supplies the nonreal partner in a class that is neither stable nor oscillating.
  have complexDominantRoot : ComplexDominantRootExists :=
    complex_dominant_root_exists_holds canonicalClasses
  exact assemblePositivityClassification coefficientsIndependent classForms
    classFormCanonicalOfUniqueness realDominantRootExistsViaCesaro complexDominantRoot
    lowMultiplicityDichotomyFromCanonical signAgreement existsComputableStableCutoff
    negativeLeadingWindow criticalNegativity assembleTameClassDichotomy
    decideNonnegativityFromClassWindows boundedRecurrenceFromValidLists

/-- The teaching proof concludes the published proposition without an added input. -/
theorem skolemPositivity : SkolemPositivity.Statement := by
  obtain ⟨classForms, multiplicity, sign, stableOrOscillating, degreeZero, tame, orderFive⟩ :=
    classificationFromTranslatedProofs
  have simpleGlobal : SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple := by
    obtain ⟨test, computableTest, correct⟩ := degreeZero.1
    refine ⟨test, computableTest, ?_⟩
    intro coefficients initial simpleInput
    obtain ⟨validInput, degreeZeroPromise⟩ :=
      simpleInputGivesDegreeZeroPromise coefficients initial simpleInput
    exact correct coefficients initial validInput degreeZeroPromise
  have simpleUltimate : SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple := by
    obtain ⟨test, computableTest, correct⟩ := degreeZero.2
    refine ⟨test, computableTest, ?_⟩
    intro coefficients initial simpleInput
    obtain ⟨validInput, degreeZeroPromise⟩ :=
      simpleInputGivesDegreeZeroPromise coefficients initial simpleInput
    exact correct coefficients initial validInput degreeZeroPromise
  exact ⟨classForms, multiplicity, sign, stableOrOscillating, tame, degreeZero, orderFive,
    simpleInputGivesDegreeZeroPromise, simpleGlobal, simpleUltimate⟩

end SkolemPositivityTeaching
