import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.CoefficientIndependence
import SkolemPositivity.DominantPartInvariance
import SkolemPositivity.DominantRemainderEstimate

/-!
# When does the dominant part determine the sign?

Fix a nonempty residue class form for the subsequence `u (L * m + r)`. In a
representation over a number field, write its value as `c * (T + R)`, where
`c` is the inverse of the embedded common denominator. The numerator `T`
uses the bases of maximal modulus, and `R` uses all remaining bases.

The arithmetic estimate `dominantNumeratorOutweighsRemainder` gives `‖R‖ < ‖T‖` beyond
a cutoff on **m**. This alone does not compare the real parts: we need
conjugation symmetry to show that **c * T** is real. Neither `c` nor `T`
is assumed real separately. The conclusion is strict agreement of signs,
not eventual nonnegativity.

Adapted from project-03, P.M05302. The sign comparison retains its source
type. The cutoff construction takes its two computable arithmetic inputs
explicitly; `SkolemPositivity.ArithmeticInputs` supplies the archive proofs
and recovers the original effective-cutoff theorem type. The reversible
version is in `Edition/P/Roth/E/EffectiveSignThreshold.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M05302 · lines 88–107 · adapted
private theorem sameSignAfterScaling {scale dominant remainder : ℂ}
    (scaleNonzero : scale ≠ 0) (dominantReal : (scale * dominant).im = 0)
    (smallerRemainder : ‖remainder‖ < ‖dominant‖) :
    0 < ((scale * dominant).re + (scale * remainder).re) * (scale * dominant).re := by
  have scaleNormPos : 0 < ‖scale‖ := norm_pos_iff.mpr scaleNonzero
  have dominantNorm : ‖scale * dominant‖ = |(scale * dominant).re| := by
    have realValue : scale * dominant = ((scale * dominant).re : ℂ) :=
      Complex.ext (by simp) (by simp [dominantReal])
    conv_lhs => rw [realValue]
    rw [Complex.norm_real, Real.norm_eq_abs]

  -- The remainder only needs an upper bound; the dominant term needs equality.
  have smallerRealPart : |(scale * remainder).re| < |(scale * dominant).re| := by
    calc
      |(scale * remainder).re| ≤ ‖scale * remainder‖ := Complex.abs_re_le_norm _
      _ = ‖scale‖ * ‖remainder‖ := norm_mul _ _
      _ < ‖scale‖ * ‖dominant‖ := mul_lt_mul_of_pos_left smallerRemainder scaleNormPos
      _ = ‖scale * dominant‖ := (norm_mul _ _).symm
      _ = |(scale * dominant).re| := dominantNorm

  -- Adding a real error of strictly smaller magnitude cannot reach or cross zero.
  rcases lt_trichotomy (scale * dominant).re 0 with negative | zero | positive
  · rw [abs_of_neg negative] at smallerRealPart
    have errorUpper := (abs_lt.mp smallerRealPart).2
    exact mul_pos_of_neg_of_neg (by linarith only [errorUpper]) negative
  · rw [zero, abs_zero] at smallerRealPart
    exact absurd smallerRealPart (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos positive] at smallerRealPart
    have errorLower := (abs_lt.mp smallerRealPart).1
    exact mul_pos (by linarith only [errorLower]) positive

-- Project 03 · P.M05302 · lines 10–107 · adapted
theorem signAgreementFromBounds
    {sumBound : ℕ → ℕ → ℕ → ℕ → ℕ} {discriminantBound dataBound : ℕ → ℕ → ℕ}
    (sumEstimate : InfinitePlaceExponentialSumBounds sumBound)
    (discriminantEstimate : GeneratorDiscriminantBounds discriminantBound)
    (canonicalClasses : ClassFormCanonical) (boundedData : AlgebraicDataBoundWith dataBound) :
    StrictDominantSignAgreement fun order height =>
      combinedGapThreshold sumBound discriminantBound order (dataBound order height) := by
  intro order height coefficients sequence recurrence residue residueInRange
    size bases polynomials givenForm nonempty m pastCutoff

  -- Lines 14–22. Replace the arbitrary form by one whose arithmetic data are
  -- controlled. A matching term witnesses that this new form is still nonempty.
  obtain ⟨K, fieldK, numberFieldK, σ, conjugateLift, fieldDegreeBound, liftSpec, forms⟩ :=
    boundedData order height coefficients sequence recurrence
  obtain ⟨count, base, poly, denominator, denominatorNonzero, _, baseHouse, coeffHouse,
      boundedForm⟩ := forms residue residueInRange
  obtain ⟨multiplicityBound, embeddedNondegenerate, conjugatePairs⟩ :=
    canonicalClasses order height coefficients sequence recurrence residue residueInRange
      count _ _ boundedForm
  rw [dominantPartIndependentOfClassForm givenForm boundedForm]
  have embeddedDenominatorNonzero : σ denominator ≠ 0 :=
    (map_ne_zero σ).mpr denominatorNonzero
  obtain ⟨matchingIndex, _⟩ := existsMatchingClassTerm
    complexExponentialPolynomialsIndependent givenForm boundedForm ⟨0, nonempty⟩

  -- Lines 23–35. Each term costs degree + 1 in the multiplicity bound. Neither
  -- embedding nor multiplication by a nonzero constant changes this cost.
  have degreePreserved (i : Fin count) :
      (C (σ denominator)⁻¹ * (poly i).map σ).natDegree = (poly i).natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero embeddedDenominatorNonzero),
      Polynomial.natDegree_map]
  have totalCost : ∑ i, ((poly i).natDegree + 1) ≤ order := by
    simpa only [degreePreserved] using multiplicityBound
  have degreeBound (i : Fin count) : (poly i).natDegree ≤ order := by
    calc
      (poly i).natDegree ≤ (poly i).natDegree + 1 := Nat.le_succ _
      _ ≤ ∑ j, ((poly j).natDegree + 1) :=
        Finset.single_le_sum (f := fun j => (poly j).natDegree + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ order := totalCost
  have countBound : count ≤ order := by
    calc
      count = ∑ _i : Fin count, (1 : ℕ) := by simp
      _ ≤ ∑ i, ((poly i).natDegree + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
      _ ≤ order := totalCost
  have nonzeroPolynomials (i : Fin count) : poly i ≠ 0 := by
    intro vanishes
    exact boundedForm.2.2.1 i (by simp [vanishes])

  -- Lines 36–44. Any torsion relation in K would survive the embedding.
  have nondegenerate : hasNondegenerateBases base := by
    constructor
    · intro i vanishes
      exact boundedForm.2.1 i (by simp [vanishes])
    · intro i j distinct exponent exponentPos torsion
      apply embeddedNondegenerate.2 i j distinct exponent exponentPos
      have embeddedTorsion := congrArg σ torsion
      rw [map_pow, map_div₀, map_one] at embeddedTorsion
      exact embeddedTorsion
  have enlargeHouse : (dataBound order height : ℝ) ≤ (dataBound order height : ℝ) + 1 :=
    le_add_of_nonneg_right zero_le_one
  have baseBound (i : Fin count) :
      IsIntegralWithHouseBound ((dataBound order height : ℝ) + 1) (base i) :=
    ⟨(baseHouse i).1, fun φ => ((baseHouse i).2 φ).trans enlargeHouse⟩
  have coefficientBound (i : Fin count) (j : ℕ) :
      IsIntegralWithHouseBound ((dataBound order height : ℝ) + 1) ((poly i).coeff j) :=
    ⟨(coeffHouse i j).1, fun φ => ((coeffHouse i j).2 φ).trans enlargeHouse⟩

  -- Lines 45–58. The maximum is attained, so the gap estimate applies even
  -- if several bases tie for largest modulus.
  have modulusBound (i : Fin count) :
      ‖σ (base i)‖ ≤ dominantModulus2 (fun j => σ (base j)) := by
    unfold dominantModulus2
    have leSup := Finset.le_sup (f := fun j => ‖σ (base j)‖₊) (Finset.mem_univ i)
    exact_mod_cast leSup
  have modulusAttained : ∃ i, ‖σ (base i)‖ = dominantModulus2 (fun j => σ (base j)) := by
    obtain ⟨maxIndex, _, maxSpec⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨matchingIndex, Finset.mem_univ _⟩ (fun i => ‖σ (base i)‖₊)
    refine ⟨maxIndex, ?_⟩
    unfold dominantModulus2
    rw [maxSpec]
    rfl

  let numeratorTerm (i : Fin count) : ℂ := σ ((poly i).eval (m : K)) * σ (base i) ^ m
  let dominant : ℂ := ∑ i ∈ maximalModulusIndices (fun j => σ (base j)), numeratorTerm i
  let remainder : ℂ := ∑ i ∈ Finset.univ.filter
      (fun i => ¬ ‖σ (base i)‖ = dominantModulus2 (fun j => σ (base j))), numeratorTerm i
  have smallerRemainder : ‖remainder‖ < ‖dominant‖ :=
    dominantNumeratorOutweighsRemainder sumEstimate discriminantEstimate σ conjugateLift liftSpec
      base poly countBound fieldDegreeBound nondegenerate nonzeroPolynomials degreeBound
      baseBound coefficientBound modulusAttained modulusBound m pastCutoff

  -- Lines 59–74. Evaluate at the natural index before or after embedding.
  -- The same identity works on all indices and on the maximal-modulus subset.
  have factorDenominator (indices : Finset (Fin count)) :
      ∑ i ∈ indices, (C (σ denominator)⁻¹ * (poly i).map σ).eval (m : ℂ) * σ (base i) ^ m =
        (σ denominator)⁻¹ * ∑ i ∈ indices, numeratorTerm i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [numeratorTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_natCast, mul_assoc]
  have fullValue : (sequence (skolemResiduePeriod order * m + residue) : ℂ) =
      (σ denominator)⁻¹ * ∑ i, numeratorTerm i := by
    rw [boundedForm.2.2.2 m, exponentialPolynomialValue]
    exact factorDenominator Finset.univ
  have splitNumerator : ∑ i, numeratorTerm i = dominant + remainder :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => ‖σ (base i)‖ = dominantModulus2 (fun j => σ (base j))) numeratorTerm).symm
  have dominantSum : ∑ i ∈ maximalModulusIndices (fun j => σ (base j)),
      (C (σ denominator)⁻¹ * (poly i).map σ).eval ((m : ℝ) : ℂ) * σ (base i) ^ m =
        (σ denominator)⁻¹ * dominant := by
    simp only [Complex.ofReal_natCast]
    exact factorDenominator (maximalModulusIndices (fun i => σ (base i)))

  -- Lines 75–87. Conjugate pairs make the scaled dominant sum real. Read
  -- both sides of the desired product in terms of the two numerator sums.
  have dominantReal : ((σ denominator)⁻¹ * dominant).im = 0 := by
    rw [← dominantSum]
    exact dominantSumImaginaryPartZero boundedForm.1 conjugatePairs (m : ℝ) m
  have dominantValue : realDominantPart (fun i => σ (base i))
      (fun i => C (σ denominator)⁻¹ * (poly i).map σ) m m = ((σ denominator)⁻¹ * dominant).re := by
    unfold realDominantPart
    rw [dominantSum]
  have sequenceValue : (sequence (skolemResiduePeriod order * m + residue) : ℝ) =
      ((σ denominator)⁻¹ * dominant).re + ((σ denominator)⁻¹ * remainder).re := by
    have realParts := congrArg Complex.re fullValue
    rw [splitNumerator, mul_add, Complex.add_re, Complex.intCast_re] at realParts
    exact realParts
  rw [dominantValue, sequenceValue]
  exact sameSignAfterScaling (inv_ne_zero embeddedDenominatorNonzero) dominantReal smallerRemainder

-- The cutoff construction of P.M05302, lines 109–116, with the two
-- imported arithmetic facts factored out as inputs.
theorem computableSignAgreementFromArithmetic
    (infinitePlaceBounds : ComputableInfinitePlaceSumBounds)
    (discriminantBounds : ComputableGeneratorDiscriminantBounds)
    (canonicalClasses : ClassFormCanonical)
    (effectiveData : AlgebraicDataBoundEffective) : ComputableSignAgreementThreshold := by
  obtain ⟨sumBound, sumComputable, sumEstimate⟩ := infinitePlaceBounds
  obtain ⟨discriminantBound, discriminantComputable, discriminantEstimate⟩ := discriminantBounds
  obtain ⟨dataBound, dataComputable, boundedData⟩ := effectiveData
  -- The witness depends only on order and height, not on the residue or its form.
  refine ⟨fun order height => combinedGapThreshold
      (fun n e d t => sumBound (n, e, d, t)) (fun n d => discriminantBound (n, d))
      order (dataBound order height), ?_, ?_⟩
  · exact computable_combined_gap_threshold sumComputable discriminantComputable dataComputable
  · exact signAgreementFromBounds sumEstimate discriminantEstimate canonicalClasses boundedData

end SkolemPositivityTeaching
