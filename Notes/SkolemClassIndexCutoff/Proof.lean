import Notes.SkolemClassIndexCutoff.AllVanishingEvaluations
import Notes.SkolemClassIndexCutoff.FormHeightFromIntegralHouseBounds
import Notes.SkolemClassIndexCutoff.NonzeroEvaluationCutoff

/-!
# Why both kinds of late zero are impossible

After taking one residue class and removing identically zero coefficient
polynomials, the surviving family is nonempty. If every coefficient
evaluation vanishes, use the integer-root bound. Otherwise use the
exponential-zero estimate with the normalized height and discriminant
bounds. The arithmetic validity of the supplied A and C functions is
needed only in the second branch.

Source: [project-03 P.M28172, lines 46–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L86).
-/

noncomputable section

namespace SkolemZeroTeaching

open SkolemClassIndexCutoffData
open CubicDiscriminantTeaching (GeneratorDiscriminantBounds)
open NumberField Polynomial

/-- The two branches contradict a strictly late zero of the nonempty grouped form. -/
theorem lateZeroImpossibleForNonemptyGroupedForm
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (exponentBound : ExponentialPolynomialZeroBounds A) (discriminantBound : GeneratorDiscriminantBounds C)
    (K : Type) [Field K] [NumberField K]
    (order size rootCount groupedCount : ℕ)
    (roots : Fin rootCount → K) (bases : Fin groupedCount → K) (polynomials : Fin groupedCount → K[X])
    (fieldDegreeBounded : Module.finrank ℚ K ≤ order.factorial)
    (rootCountBounded : rootCount ≤ order) (groupedCountBounded : groupedCount ≤ rootCount)
    (nondegenerate : hasNondegenerateBases bases)
    (rootsBounded : ∀ i, IsIntegralWithHouseBound (size + 1) (roots i))
    (generates : IntermediateField.adjoin ℚ (Set.range roots) = ⊤)
    (groupedCountPositive : 0 < groupedCount) (polynomialsNonzero : ∀ i, polynomials i ≠ 0)
    (degreesBounded : ∀ i, (polynomials i).natDegree < order)
    (basesBounded : ∀ i,
      IsIntegralWithHouseBound (((size + 1) ^ skolemResiduePeriod order : ℕ) : ℝ) (bases i))
    (radiusAtLeastOne : (1 : ℝ) ≤ zeroThreshold order size)
    (coefficientsBounded : ∀ i j, IsIntegralWithHouseBound (zeroThreshold order size) ((polynomials i).coeff j))
    (index : ℕ) (late : levelBound A C order size < index)
    (vanishing : exponentialPolynomialValue bases polynomials index = 0) : False := by
  classical
  by_cases allEvaluationsVanish : ∀ i, (polynomials i).eval ((index : ℤ) : K) = 0
  · exact allEvaluationsVanishContradictsLateIndex A C K order size groupedCount polynomials
      groupedCountPositive polynomialsNonzero radiusAtLeastOne coefficientsBounded index late allEvaluationsVanish
  · have someEvaluationNonzero := not_forall.mp allEvaluationsVanish
    exact nonzeroEvaluationContradictsLateZero A C formHeightLeLogOfIntegralHouseBound
      exponentBound discriminantBound K order size rootCount groupedCount roots bases polynomials
      fieldDegreeBounded rootCountBounded groupedCountBounded nondegenerate rootsBounded generates
      degreesBounded basesBounded radiusAtLeastOne coefficientsBounded index late vanishing someEvaluationNonzero

end SkolemZeroTeaching
