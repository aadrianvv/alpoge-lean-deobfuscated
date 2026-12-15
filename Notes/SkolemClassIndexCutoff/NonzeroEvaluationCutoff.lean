import Notes.SkolemClassIndexCutoff.StatementData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The level bound when some coefficient evaluation is nonzero

A surviving coefficient evaluation permits the exponential-zero
estimate. To apply it at the explicit level bound, control three
quantities separately: the height of the grouped bases, the sum of
grouped coefficient heights, and the logarithmic discriminant. The
generators for the discriminant are the original roots, not the
possibly shorter grouped list.

The actual parameters of both supplied estimates lie in their
respective finite-sum envelopes. No monotonicity of the bounds is
assumed. This branch takes the height, exponent and discriminant
estimates as hypotheses.

Source: [project-03 P.M28172, lines 18–23 and 55–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L18-L86).
-/

noncomputable section

namespace SkolemZeroTeaching

open SkolemClassIndexCutoffData
open CubicDiscriminantTeaching (GeneratorDiscriminantBounds generatorAbsoluteLogHeight)
open NumberField Polynomial

/-- An in-range entry is bounded by the whole rectangular sum. -/
theorem entryLeRectangularSum (f : ℕ → ℕ → ℕ) {row column lastRow lastColumn : ℕ}
    (rowLe : row ≤ lastRow) (columnLe : column ≤ lastColumn) :
    f row column ≤ ∑ i ∈ Finset.range (lastRow + 1), ∑ j ∈ Finset.range (lastColumn + 1), f i j := by
  have columnIncluded : column ∈ Finset.range (lastColumn + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr columnLe)
  have rowIncluded : row ∈ Finset.range (lastRow + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr rowLe)
  calc
    f row column ≤ ∑ j ∈ Finset.range (lastColumn + 1), f row j :=
      Finset.single_le_sum (f := f row) (fun _ _ => Nat.zero_le _) columnIncluded
    _ ≤ ∑ i ∈ Finset.range (lastRow + 1), ∑ j ∈ Finset.range (lastColumn + 1), f i j :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (lastColumn + 1), f i j)
        (fun _ _ => Nat.zero_le _) rowIncluded

private theorem logLeArgument {value : ℝ} (positive : 0 < value) : Real.log value ≤ value :=
  (Real.log_le_sub_one_of_pos positive).trans (sub_le_self _ zero_le_one)

/-- The nonzero-evaluation branch contradicts a strictly late zero. -/
theorem nonzeroEvaluationContradictsLateZero
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (heightBound : FormHeightLeLogHouseSpec) (exponentBound : ExponentialPolynomialZeroBounds A)
    (discriminantBound : GeneratorDiscriminantBounds C)
    (K : Type) [Field K] [NumberField K]
    (order size rootCount groupedCount : ℕ)
    (roots : Fin rootCount → K) (bases : Fin groupedCount → K) (polynomials : Fin groupedCount → K[X])
    (fieldDegreeBounded : Module.finrank ℚ K ≤ order.factorial)
    (rootCountBounded : rootCount ≤ order) (groupedCountBounded : groupedCount ≤ rootCount)
    (nondegenerate : hasNondegenerateBases bases)
    (rootsBounded : ∀ i, IsIntegralWithHouseBound (size + 1) (roots i))
    (generates : IntermediateField.adjoin ℚ (Set.range roots) = ⊤)
    (degreesBounded : ∀ i, (polynomials i).natDegree < order)
    (basesBounded : ∀ i,
      IsIntegralWithHouseBound (((size + 1) ^ skolemResiduePeriod order : ℕ) : ℝ) (bases i))
    (radiusAtLeastOne : (1 : ℝ) ≤ zeroThreshold order size)
    (coefficientsBounded : ∀ i j, IsIntegralWithHouseBound (zeroThreshold order size) ((polynomials i).coeff j))
    (index : ℕ) (late : levelBound A C order size < index)
    (vanishing : exponentialPolynomialValue bases polynomials index = 0)
    (someEvaluationNonzero : ∃ i, (polynomials i).eval ((index : ℤ) : K) ≠ 0) : False := by
  have groupedCountLeOrder := groupedCountBounded.trans rootCountBounded
  have powerBoundAtLeastOne : (1 : ℝ) ≤ (((size + 1) ^ skolemResiduePeriod order : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos size)
  have baseHeight : generatorAbsoluteLogHeight bases ≤ (skolemResiduePeriod order : ℝ) * (size + 1) := by
    calc
      generatorAbsoluteLogHeight bases ≤ Real.log (((size + 1) ^ skolemResiduePeriod order : ℕ) : ℝ) :=
        heightBound K groupedCount _ bases powerBoundAtLeastOne basesBounded
      _ = (skolemResiduePeriod order : ℝ) * Real.log (size + 1) := by
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]
      _ ≤ (skolemResiduePeriod order : ℝ) * (size + 1) :=
        mul_le_mul_of_nonneg_left (logLeArgument (by positivity)) (Nat.cast_nonneg _)
  have coefficientHeight :
      (∑ i, generatorAbsoluteLogHeight (fun j : Fin (order + 1) => (polynomials i).coeff j)) ≤
        (order : ℝ) * zeroThreshold order size := by
    have onePolynomial (i : Fin groupedCount) :
        generatorAbsoluteLogHeight (fun j : Fin (order + 1) => (polynomials i).coeff j) ≤ zeroThreshold order size :=
      (heightBound K _ _ _ radiusAtLeastOne (fun j => coefficientsBounded i j)).trans
        (logLeArgument (lt_of_lt_of_le zero_lt_one radiusAtLeastOne))
    calc
      _ ≤ ∑ _i : Fin groupedCount, (zeroThreshold order size : ℝ) :=
        Finset.sum_le_sum fun i _ => onePolynomial i
      _ = (groupedCount : ℝ) * zeroThreshold order size := by simp
      _ ≤ (order : ℝ) * zeroThreshold order size :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast groupedCountLeOrder) (Nat.cast_nonneg _)
  have rootsHeight : generatorAbsoluteLogHeight roots ≤ (size : ℝ) + 1 :=
    (heightBound K rootCount _ roots (le_add_of_nonneg_left (Nat.cast_nonneg size)) rootsBounded).trans
      (logLeArgument (by positivity))
  have discrCoefficient :
      (C rootCount (Module.finrank ℚ K) : ℝ) ≤ sumConstC C order := by
    exact_mod_cast entryLeRectangularSum C rootCountBounded fieldDegreeBounded
  have discrHeight :
      Real.log |(discr K : ℝ)| ≤ (sumConstC C order : ℝ) * (size + 2) := by
    calc
      Real.log |(discr K : ℝ)| ≤ (C rootCount (Module.finrank ℚ K) : ℝ) * (1 + generatorAbsoluteLogHeight roots) :=
        discriminantBound rootCount _ K rfl roots generates
      _ ≤ (C rootCount (Module.finrank ℚ K) : ℝ) * (size + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [rootsHeight]) (Nat.cast_nonneg _)
      _ ≤ (sumConstC C order : ℝ) * (size + 2) :=
        mul_le_mul_of_nonneg_right discrCoefficient (by positivity)
  have exponentCoefficient :
      (A groupedCount order (Module.finrank ℚ K) : ℝ) ≤ sumConstA A order := by
    exact_mod_cast
      entryLeRectangularSum (fun n d => A n order d) groupedCountLeOrder fieldDegreeBounded
  let envelope : ℝ := 1 + (skolemResiduePeriod order : ℝ) * (size + 1) +
    (order : ℝ) * zeroThreshold order size + (sumConstC C order : ℝ) * (size + 2)
  have envelopeNonnegative : 0 ≤ envelope := by
    dsimp only [envelope]
    positivity
  have actualHeightBudget :
      1 + exponentialPolynomialHeight order bases polynomials + Real.log |(discr K : ℝ)| ≤ envelope := by
    unfold exponentialPolynomialHeight envelope
    linarith only [baseHeight, coefficientHeight, discrHeight]
  have rawIndexBound := exponentBound groupedCount order _ K rfl bases polynomials nondegenerate
    (fun i => (degreesBounded i).le) index
    (by simpa [exponentialPolynomialValue] using vanishing) someEvaluationNonzero
  have indexBound :
      (index : ℝ) ≤ (A groupedCount order (Module.finrank ℚ K) : ℝ) *
        (1 + exponentialPolynomialHeight order bases polynomials + Real.log |(discr K : ℝ)|) := by
    simpa only [Int.cast_natCast, Nat.abs_cast] using rawIndexBound
  have indexWithinEnvelope : (index : ℝ) ≤ (sumConstA A order : ℝ) * envelope :=
    indexBound.trans ((mul_le_mul_of_nonneg_left actualHeightBudget (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right exponentCoefficient envelopeNonnegative))
  have levelFormula : (levelBound A C order size : ℝ) =
      (sumConstA A order : ℝ) * envelope + zeroThreshold order size + 1 := by
    simp only [levelBound, envelope, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have envelopeWithinLevel : (sumConstA A order : ℝ) * envelope ≤ levelBound A C order size := by
    rw [levelFormula]
    calc
      _ ≤ (sumConstA A order : ℝ) * envelope + zeroThreshold order size :=
        le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have lateReal : (levelBound A C order size : ℝ) < index := by exact_mod_cast late
  exact (not_lt_of_ge (indexWithinEnvelope.trans envelopeWithinLevel)) lateReal

end SkolemZeroTeaching
