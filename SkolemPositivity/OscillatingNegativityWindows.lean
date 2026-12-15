import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.U.UniformWindowThresholdComputability
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers

/-!
# A bounded wait for negative terms in an oscillating class

Oscillation asserts only that the dominant leading-degree sum is negative
at some index. It does not say that the recurrence is negative there. The
imported quantitative window theorem finds a late index where that sum is
negative by at least `radius ^ m / depthDenominator`. Multiplying the
dominant part by `m` lets us compare the leading contribution and the
lower-degree terms against the same positive factor `m ^ topDegree * radius ^ m`.
Beyond the prescribed threshold the leading term wins. Strict sign agreement
then transfers the negative sign to the original recurrence.

Adapted from project-03, P.M53760 (Alpöge–Anonymous–Claude), retaining all four
declaration types. The reversible reading draft is
`Edition/P/Roth/O/OscillatingNegativityWindows.lean`. The finite-window
negativity theorem for the modulus layer, the height facts, and the
definitions and computability of the uniform cutoffs are imported.
The algebraic-data and sign estimates remain inputs to the translated theorems.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M53760 · lines 11–14 · adapted
/-- Replace the exponential norm bound by the natural power used in the cutoff. -/
private theorem expNatLeThreePow (exponent : ℕ) : Real.exp exponent ≤ (3 : ℝ) ^ exponent := by
  rw [← Real.exp_one_pow]
  have expOneLeThree : Real.exp 1 ≤ 3 := by
    have decimalBound := Real.exp_one_lt_d9
    norm_num at decimalBound ⊢
    linarith
  exact pow_le_pow_left₀ (Real.exp_pos 1).le expOneLeThree exponent

-- Project 03 · P.M53760 · lines 16–88 · adapted
/-- Match a term in two equal sums by subtracting over the union of their bases.
The left term has a nonzero polynomial, so its matching base cannot be absent. -/
theorem matchExponentialPolynomialTerm (independence : ExpPolyVanishingUnique)
    {leftSize rightSize : ℕ} {leftBases : Fin leftSize → ℂ}
    {leftPolys : Fin leftSize → ℂ[X]} {rightBases : Fin rightSize → ℂ}
    {rightPolys : Fin rightSize → ℂ[X]} (leftDistinct : Function.Injective leftBases)
    (leftNonzeroBases : ∀ i, leftBases i ≠ 0) (leftNonzeroPolynomials : ∀ i, leftPolys i ≠ 0)
    (rightDistinct : Function.Injective rightBases) (rightNonzeroBases : ∀ j, rightBases j ≠ 0)
    (sameValues : ∀ m, exponentialPolynomialValue leftBases leftPolys m =
      exponentialPolynomialValue rightBases rightPolys m) (i : Fin leftSize) :
    ∃ j, rightBases j = leftBases i ∧ rightPolys j = leftPolys i := by
  classical
  set unionOfBases : Finset ℂ := Finset.univ.image leftBases ∪ Finset.univ.image rightBases
    with unionDefinition
  have leftInUnion : ∀ i', leftBases i' ∈ unionOfBases := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have rightInUnion : ∀ j, rightBases j ∈ unionOfBases := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let differenceAtBase (base : ℂ) : ℂ[X] :=
    (∑ i' ∈ Finset.univ.filter (fun i' => leftBases i' = base), leftPolys i') -
      ∑ j ∈ Finset.univ.filter (fun j => rightBases j = base), rightPolys j
  let enumeratedBases (j : Fin unionOfBases.card) : ℂ := (unionOfBases.equivFin.symm j : unionOfBases)
  have enumerationInjective : Function.Injective enumeratedBases := fun a b h =>
    unionOfBases.equivFin.symm.injective (Subtype.ext h)
  have enumerationNonzero : ∀ a, enumeratedBases a ≠ 0 := by
    intro a
    have memUnion : enumeratedBases a ∈ unionOfBases := (unionOfBases.equivFin.symm a).2
    rw [unionDefinition, Finset.mem_union, Finset.mem_image, Finset.mem_image] at memUnion
    rcases memUnion with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact leftNonzeroBases i'
    · rw [← hj]; exact rightNonzeroBases j
  -- Group each sum by its base, then subtract the two grouped sums.
  have groupByBase {size : ℕ} (bases : Fin size → ℂ) (polynomials : Fin size → ℂ[X])
      (inUnion : ∀ j, bases j ∈ unionOfBases) (m : ℕ) :
      ∑ b ∈ unionOfBases,
        (∑ j ∈ Finset.univ.filter (fun j => bases j = b), polynomials j).eval (m : ℂ) * b ^ m =
      exponentialPolynomialValue bases polynomials m := by
    rw [exponentialPolynomialValue,
      ← Finset.sum_fiberwise_of_maps_to (g := bases) (t := unionOfBases) (fun j _ => inUnion j)
        (fun j => (polynomials j).eval (m : ℂ) * bases j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have differenceVanishes : ∀ m : ℕ,
      exponentialPolynomialValue enumeratedBases (fun j => differenceAtBase (enumeratedBases j)) m =
        0 := by
    intro m
    have sumOverUnion :
        exponentialPolynomialValue enumeratedBases (fun j => differenceAtBase (enumeratedBases j)) m =
          ∑ b ∈ unionOfBases, (differenceAtBase b).eval (m : ℂ) * b ^ m := by
      simp only [exponentialPolynomialValue, enumeratedBases]
      exact (Equiv.sum_comp unionOfBases.equivFin.symm
        (fun x : unionOfBases => (differenceAtBase x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort unionOfBases (fun b => (differenceAtBase b).eval (m : ℂ) * b ^ m))
    rw [sumOverUnion]
    simp only [differenceAtBase, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [groupByBase leftBases leftPolys leftInUnion m,
      groupByBase rightBases rightPolys rightInUnion m, sameValues m, sub_self]

  -- Uniqueness kills each difference, including the one at the selected base.
  have allDifferencesZero := independence unionOfBases.card enumeratedBases
    (fun j => differenceAtBase (enumeratedBases j))
    enumerationInjective enumerationNonzero differenceVanishes
  have differenceAtSelectedBaseZero : differenceAtBase (leftBases i) = 0 := by
    simpa only [enumeratedBases, Equiv.symm_apply_apply] using
      allDifferencesZero (unionOfBases.equivFin ⟨leftBases i, leftInUnion i⟩)
  have leftFiberSumsToSelectedPolynomial :
      ∑ i' ∈ Finset.univ.filter (fun i' => leftBases i' = leftBases i), leftPolys i' =
        leftPolys i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' differentIndex
      exact absurd (leftDistinct (Finset.mem_filter.1 hi').2) differentIndex
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => leftBases i' = leftBases i) hi
  have rightFiberSumsToSelectedPolynomial :
      ∑ j ∈ Finset.univ.filter (fun j => rightBases j = leftBases i), rightPolys j =
        leftPolys i := by
    dsimp only [differenceAtBase] at differenceAtSelectedBaseZero
    rw [leftFiberSumsToSelectedPolynomial, sub_eq_zero] at differenceAtSelectedBaseZero
    exact differenceAtSelectedBaseZero.symm
  by_cases matchingBaseExists : ∃ j, rightBases j = leftBases i
  · obtain ⟨j, hj⟩ := matchingBaseExists
    refine ⟨j, hj, ?_⟩
    rw [← rightFiberSumsToSelectedPolynomial, Finset.sum_eq_single j]
    · intro j' hj' differentIndex
      exact absurd (rightDistinct ((Finset.mem_filter.1 hj').2.trans hj.symm)) differentIndex
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => rightBases j' = leftBases i) hj'
  · exfalso
    push Not at matchingBaseExists
    rw [Finset.filter_false_of_mem (fun j _ => matchingBaseExists j), Finset.sum_empty]
      at rightFiberSumsToSelectedPolynomial
    exact leftNonzeroPolynomials i rightFiberSumsToSelectedPolynomial.symm

-- Project 03 · P.M53760 · lines 90–299 · adapted
/-- Derive the window guarantee on a recurrence class from arithmetic data
and the strict sign agreement threshold. -/
theorem oscillatingWindowFromBounds (independence : ExpPolyVanishingUnique)
    (canonicalClasses : ClassFormCanonical) {houseBound signStart : ℕ → ℕ → ℕ}
    (boundedAlgebraicData : AlgebraicDataBoundWith houseBound)
    (signAgreement : StrictDominantSignAgreement signStart) :
    NegativeLeadingWindow (uniformThresholdBound houseBound signStart)
      (uniformWindowBound houseBound) := by
  intro order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm someNegativeLeadingValue start startBeyondThreshold
  classical

  -- Match the supplied class with the bounded algebraic representation. This
  -- gives an algebraic preimage of every base and every polynomial coefficient.
  obtain ⟨K, _, _, embedding, conjugationLift, fieldDegreeBound, liftsConjugation,
    algebraicClassForms⟩ := boundedAlgebraicData order height coefficients sequence recurrence
  obtain ⟨_, algebraicBases, numerators, denominator, _, denominatorHouseBound,
    baseHouseBound, numeratorHouseBound, algebraicForm⟩ := algebraicClassForms residue residueInRange
  have multiplicityBound :=
    (canonicalClasses order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm).1
  have matchingAlgebraicTerm (i : Fin size) :
      ∃ j, embedding (algebraicBases j) = bases i ∧
        C (embedding denominator)⁻¹ * (numerators j).map embedding = polynomials i :=
    matchExponentialPolynomialTerm independence classForm.1 classForm.2.1 classForm.2.2.1
      algebraicForm.1 algebraicForm.2.1
      (fun m => (classForm.2.2.2 m).symm.trans (algebraicForm.2.2.2 m)) i
  choose selectMatching matchedBase matchedPolynomial using matchingAlgebraicTerm
  have coefficientFromField (i : Fin size) (j : ℕ) :
      (polynomials i).coeff j =
        embedding ((numerators (selectMatching i)).coeff j * denominator⁻¹) := by
    rw [← matchedPolynomial i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring

  -- Passing to logarithmic heights costs at most B for an integral input
  -- and at most 2B for a numerator divided by the common denominator.
  let algebraicHeight := 2 * houseBound order height
  let fieldDegree := Module.finrank ℚ K
  have heightLeHouse (x : K) (house : IsIntegralWithHouseBound (houseBound order height) x) :
      scalarHeight x ≤ houseBound order height := by
    have houseNonnegative : (0 : ℝ) ≤ houseBound order height := Nat.cast_nonneg _
    have enlargedHouse : IsIntegralWithHouseBound ((houseBound order height : ℝ) + 1) x :=
      ⟨house.1, fun σ => (house.2 σ).trans (by linarith)⟩
    have heightLeLog := form_height_le_log_of_house_bound K 1 ((houseBound order height : ℝ) + 1)
      ![x] (by linarith) (fun j => by fin_cases j; exact enlargedHouse)
    have logLeHouse :=
      Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < houseBound order height + 1)
    change formHeight2 ![x] ≤ _
    linarith
  have heightOfProduct (x y : K) : scalarHeight (x * y) ≤ scalarHeight x + scalarHeight y :=
    (scalar_height_bounds_of_identities normalized_log_height_identities K x y).1
  have heightOfInverse (x : K) : scalarHeight x⁻¹ = scalarHeight x := by
    simpa using
      height_zpow_of_logHeight_bridge normalized_log_height_identities K x (-1)
  have coefficientHeightBound (i : Fin size) (j : ℕ) :
      scalarHeight ((numerators (selectMatching i)).coeff j * denominator⁻¹) ≤ algebraicHeight := by
    have productBound := heightOfProduct ((numerators (selectMatching i)).coeff j) denominator⁻¹
    rw [heightOfInverse] at productBound
    have heightOfNumerator := heightLeHouse _ (numeratorHouseBound (selectMatching i) j)
    have heightOfDenominator := heightLeHouse _ denominatorHouseBound
    dsimp only [algebraicHeight]
    push_cast
    linarith

  -- The leading coefficients are taken at one common degree. Coefficients
  -- above an individual polynomial's degree are zero, as required by the sum.
  let topDegree := maximalDominantDegree bases polynomials
  let radius := dominantModulus2 bases
  let liftedBases (i : Fin size) := algebraicBases (selectMatching i)
  let liftedLeadingCoeffs (i : Fin size) :=
    (numerators (selectMatching i)).coeff topDegree * denominator⁻¹
  have embeddedBase (i : Fin size) : embedding (liftedBases i) = bases i := matchedBase i
  have embeddedLeadingCoeff (i : Fin size) :
      embedding (liftedLeadingCoeffs i) = (polynomials i).coeff topDegree :=
    (coefficientFromField i topDegree).symm
  have leadingValueEqualsModulusLayer (m : ℕ) :
      dominantLead2 bases polynomials m =
        (modulusLayerSum (fun i => embedding (liftedLeadingCoeffs i))
          (fun i => embedding (liftedBases i)) radius m).re := by
    simp only [dominantLead2, modulusLayerSum, maximalModulusIndices, radius,
      embeddedBase, embeddedLeadingCoeff, topDegree]
  have liftedBasesNonzero (i : Fin size) : liftedBases i ≠ 0 :=
    fun zero => classForm.2.1 i (by rw [← embeddedBase i, zero, map_zero])
  have liftedBaseHeightBound (i : Fin size) : scalarHeight (liftedBases i) ≤ algebraicHeight := by
    have baseHeight := heightLeHouse _ (baseHouseBound (selectMatching i))
    have houseNonnegative : (0 : ℝ) ≤ houseBound order height := Nat.cast_nonneg _
    dsimp only [liftedBases, algebraicHeight]
    push_cast
    linarith
  have liftedLeadingCoeffHeightBound (i : Fin size) :
      scalarHeight (liftedLeadingCoeffs i) ≤ algebraicHeight := coefficientHeightBound i topDegree
  have modulusLayerTakesNegativeValue : ∃ m₀,
      (modulusLayerSum (fun i => embedding (liftedLeadingCoeffs i))
        (fun i => embedding (liftedBases i)) radius m₀).re < 0 := by
    obtain ⟨m₀, negative⟩ := someNegativeLeadingValue
    exact ⟨m₀, by rw [← leadingValueEqualsModulusLayer]; exact negative⟩
  obtain ⟨m, pastStart, beforeWindowEnd, negativeLeadingDepth⟩ :=
    exists_negative_in_window embedding conjugationLift liftsConjugation
      size algebraicHeight liftedBases liftedLeadingCoeffs radius liftedBasesNonzero
      liftedBaseHeightBound liftedLeadingCoeffHeightBound modulusLayerTakesNegativeValue start
  rw [← leadingValueEqualsModulusLayer] at negativeLeadingDepth

  -- The window theorem uses the actual number of terms and field degree.
  -- Both fit in the two finite ranges that define the uniform cutoffs.
  have sizeBound : size ≤ order := by
    have oneForEachTerm : ∑ _i : Fin size, 1 ≤ ∑ i, ((polynomials i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at oneForEachTerm
    exact oneForEachTerm.trans multiplicityBound
  have degreeBound : topDegree ≤ order := by
    refine Finset.sup_le fun i _ => ?_
    have singleMultiplicity : (polynomials i).natDegree + 1 ≤
        ∑ i, ((polynomials i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (polynomials i).natDegree + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_succ _).trans (singleMultiplicity.trans multiplicityBound)
  have dominantCountBound : (maximalModulusIndices bases).card ≤ order :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact sizeBound)
  have nonempty : 0 < size := by
    rcases Nat.eq_zero_or_pos size with rfl | positiveSize
    · obtain ⟨m₀, negative⟩ := someNegativeLeadingValue
      rw [dominantLead2, maximalModulusIndices, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at negative
      exact False.elim ((lt_irrefl 0) negative)
    · exact positiveSize
  have actualPairBelowSup (bound : ℕ → ℕ → ℕ) :
      bound size fieldDegree ≤
        (Finset.range (order + 1)).sup (fun n =>
          (Finset.range (order.factorial + 1)).sup (bound n)) :=
    (Finset.le_sup (f := bound size) (Finset.mem_range.2 (Nat.lt_succ_of_le fieldDegreeBound))).trans
      (Finset.le_sup (f := fun n => (Finset.range (order.factorial + 1)).sup (bound n))
        (Finset.mem_range.2 (Nat.lt_succ_of_le sizeBound)))
  refine ⟨m, pastStart, ?_, ?_⟩
  · have actualWindowLeUniform :
        negativeWindowLength size fieldDegree algebraicHeight ≤ uniformWindowBound houseBound order height :=
      actualPairBelowSup (fun n d => negativeWindowLength n d algebraicHeight)
    exact beforeWindowEnd.trans_le (Nat.add_le_add_left actualWindowLeUniform start)

  -- The larger cutoff serves two independent purposes: the recurrence
  -- agrees in sign with its dominant part, and the leading degree wins.
  have pastUniformThreshold := startBeyondThreshold.trans pastStart
  have pastSignThreshold : signStart order height ≤ m :=
    (le_max_left _ _).trans pastUniformThreshold
  let dominationCost (n d : ℕ) :=
    negativeDepthDenominator n d algebraicHeight * order * order * 3 ^ (d * algebraicHeight)
  have pastDominationThreshold : dominationCost size fieldDegree + 1 ≤ m :=
    (Nat.add_le_add_right (actualPairBelowSup dominationCost) 1).trans
      ((le_max_right _ _).trans pastUniformThreshold)
  let depthDenominator := negativeDepthDenominator size fieldDegree algebraicHeight
  let coefficientCap := (3 : ℝ) ^ (fieldDegree * algebraicHeight)
  have depthDenominatorPositive : (0 : ℝ) < depthDenominator := by
    exact Nat.cast_pos.2 (by dsimp only [depthDenominator, negativeDepthDenominator, nonvanishingDepth]; positivity)
  have realDominationThreshold : (depthDenominator : ℝ) * order * order * coefficientCap + 1 ≤ m := by
    dsimp only [coefficientCap]
    exact_mod_cast (show depthDenominator * order * order * 3 ^ (fieldDegree * algebraicHeight) + 1 ≤ m
      from pastDominationThreshold)
  have coefficientCapNonnegative : 0 ≤ coefficientCap := by dsimp only [coefficientCap]; positivity
  have dominationCostNonnegative : (0 : ℝ) ≤ (depthDenominator : ℝ) * order * order * coefficientCap := by
    positivity
  have oneLeIndex : (1 : ℝ) ≤ m := by linarith
  have indexPositive : (0 : ℝ) < m := zero_lt_one.trans_le oneLeIndex
  have dominantBaseNorm (i : Fin size) (dominant : i ∈ maximalModulusIndices bases) :
      ‖bases i‖ = radius := (Finset.mem_filter.1 dominant).2
  have radiusPositive : 0 < radius := by
    have belowSup : ‖bases ⟨0, nonempty⟩‖₊ ≤ Finset.univ.sup fun i => ‖bases i‖₊ :=
      Finset.le_sup (f := fun i => ‖bases i‖₊) (Finset.mem_univ _)
    have normLeRadius : ‖bases ⟨0, nonempty⟩‖ ≤ radius := by
      dsimp only [radius, dominantModulus2]
      exact_mod_cast belowSup
    exact (norm_pos_iff.2 (classForm.2.1 _)).trans_le normLeRadius
  have coefficientNormBound (i : Fin size) (j : ℕ) : ‖(polynomials i).coeff j‖ ≤ coefficientCap := by
    rw [coefficientFromField]
    dsimp only [coefficientCap]
    refine ((scalar_height_basic_facts K).2.2.2.2.2 embedding _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (expNatLeThreePow (fieldDegree * algebraicHeight))
    push_cast
    exact mul_le_mul_of_nonneg_left (coefficientHeightBound i j) (Nat.cast_nonneg _)

  -- Separate the leading degree from everything of smaller degree in the
  -- dominant-modulus layer. After multiplying by m, the common bound for
  -- each lower-degree term contains the same factor m^d * radius^m.
  let lowerDegreePart : ℂ := ∑ i ∈ maximalModulusIndices bases,
    ∑ j ∈ Finset.range topDegree, (polynomials i).coeff j * (m : ℂ) ^ j * bases i ^ m
  have dominantPartSplit :
      realDominantPart bases polynomials m m =
        (m : ℝ) ^ topDegree * dominantLead2 bases polynomials m + lowerDegreePart.re := by
    have splitBeforeRealPart :
        ∑ i ∈ maximalModulusIndices bases, (polynomials i).eval ((m : ℝ) : ℂ) * bases i ^ m =
          ((m : ℝ) ^ topDegree : ℝ) *
            ∑ i ∈ maximalModulusIndices bases, (polynomials i).coeff topDegree * bases i ^ m
          + lowerDegreePart := by
      dsimp only [lowerDegreePart]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i dominant => ?_
      have polynomialDegreeLt : (polynomials i).natDegree < topDegree + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (polynomials i).natDegree) dominant)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' polynomialDegreeLt, Finset.sum_range_succ,
        add_mul, Finset.sum_mul]
      push_cast
      ring
    rw [realDominantPart, splitBeforeRealPart, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have scaledLowerTermBound (i : Fin size) (dominant : i ∈ maximalModulusIndices bases)
      (j : ℕ) (smallerDegree : j ∈ Finset.range topDegree) :
      (m : ℝ) * ‖(polynomials i).coeff j * (m : ℂ) ^ j * bases i ^ m‖ ≤
        coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, dominantBaseNorm i dominant]
    have lowerPowerBound : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ topDegree := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ oneLeIndex (Finset.mem_range.1 smallerDegree)
    have coefficientTimesPower :
        ‖(polynomials i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ coefficientCap * (m : ℝ) ^ topDegree :=
      mul_le_mul (coefficientNormBound i j) lowerPowerBound (by positivity) coefficientCapNonnegative
    calc (m : ℝ) * (‖(polynomials i).coeff j‖ * (m : ℝ) ^ j * radius ^ m)
        = ‖(polynomials i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * radius ^ m := by ring
      _ ≤ coefficientCap * (m : ℝ) ^ topDegree * radius ^ m :=
        mul_le_mul_of_nonneg_right coefficientTimesPower (pow_nonneg radiusPositive.le _)
      _ = coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) := by ring
  have scaledLowerPartBound :
      (m : ℝ) * ‖lowerDegreePart‖ ≤ order * order * coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) := by
    have termBoundNonnegative : 0 ≤ coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) := by positivity
    have termCountBound : ((maximalModulusIndices bases).card : ℝ) * topDegree ≤ order * order := by
      exact_mod_cast Nat.mul_le_mul dominantCountBound degreeBound
    calc (m : ℝ) * ‖lowerDegreePart‖
        ≤ (m : ℝ) * ∑ i ∈ maximalModulusIndices bases, ∑ j ∈ Finset.range topDegree,
            ‖(polynomials i).coeff j * (m : ℂ) ^ j * bases i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ indexPositive.le
          dsimp only [lowerDegreePart]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ maximalModulusIndices bases, ∑ j ∈ Finset.range topDegree,
            (m : ℝ) * ‖(polynomials i).coeff j * (m : ℂ) ^ j * bases i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ maximalModulusIndices bases,
            ∑ _j ∈ Finset.range topDegree, coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => scaledLowerTermBound i hi j hj
      _ = ((maximalModulusIndices bases).card : ℝ) * topDegree *
            (coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ order * order * (coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m)) :=
          mul_le_mul_of_nonneg_right termCountBound termBoundNonnegative
      _ = order * order * coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) := by ring

  -- The coefficient of the common positive factor is strictly negative.
  have commonFactorPositive : 0 < (m : ℝ) ^ topDegree * radius ^ m := by positivity
  have strictCoefficientGap : (order : ℝ) * order * coefficientCap < m / depthDenominator := by
    rw [lt_div_iff₀ depthDenominatorPositive]
    linarith
  have scaledLeadingValue :
      (m : ℝ) * dominantLead2 bases polynomials m ≤ -(radius ^ m) * (m / depthDenominator) := by
    calc (m : ℝ) * dominantLead2 bases polynomials m
        ≤ (m : ℝ) * (-(radius ^ m) / depthDenominator) :=
          mul_le_mul_of_nonneg_left negativeLeadingDepth indexPositive.le
      _ = -(radius ^ m) * (m / depthDenominator) := by ring
  have scaledLowerRealPart :
      (m : ℝ) * lowerDegreePart.re ≤
        order * order * coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) indexPositive.le).trans scaledLowerPartBound
  have scaledDominantPartNegative : (m : ℝ) * realDominantPart bases polynomials m m < 0 := by
    calc (m : ℝ) * realDominantPart bases polynomials m m
        = (m : ℝ) ^ topDegree * ((m : ℝ) * dominantLead2 bases polynomials m) +
            (m : ℝ) * lowerDegreePart.re := by rw [dominantPartSplit]; ring
      _ ≤ (m : ℝ) ^ topDegree * (-(radius ^ m) * (m / depthDenominator)) +
            order * order * coefficientCap * ((m : ℝ) ^ topDegree * radius ^ m) :=
          add_le_add (mul_le_mul_of_nonneg_left scaledLeadingValue (pow_nonneg indexPositive.le _))
            scaledLowerRealPart
      _ = (m : ℝ) ^ topDegree * radius ^ m *
            (order * order * coefficientCap - m / depthDenominator) := by ring
      _ < 0 := mul_neg_of_pos_of_neg commonFactorPositive (sub_neg.2 strictCoefficientGap)
  have dominantPartNegative : realDominantPart bases polynomials m m < 0 := by
    apply lt_of_not_ge
    intro nonnegative
    exact (not_lt_of_ge (mul_nonneg indexPositive.le nonnegative)) scaledDominantPartNegative

  -- The product is positive by strict sign agreement. Its dominant factor
  -- is negative, so the recurrence term at the original index is negative.
  have positiveSignProduct := signAgreement order height coefficients sequence recurrence
    residue residueInRange size bases polynomials classForm nonempty m pastSignThreshold
  exact_mod_cast neg_of_mul_pos_left positiveSignProduct dominantPartNegative.le

-- Project 03 · P.M53760 · lines 301–306 · adapted
/-- The same uniform start and length are computable if the two input bounds are. -/
theorem effectiveOscillatingWindow (independence : ExpPolyVanishingUnique)
    (canonicalClasses : ClassFormCanonical) (effectiveAlgebraicData : AlgebraicDataBoundEffective)
    (effectiveSignAgreement : ComputableSignAgreementThreshold) : OscillatingWindowEffective := by
  obtain ⟨houseBound, houseComputable, bounds⟩ := effectiveAlgebraicData
  obtain ⟨signStart, signStartComputable, signAgreement⟩ := effectiveSignAgreement
  exact ⟨uniformThresholdBound houseBound signStart, uniformWindowBound houseBound,
    computable_uniform_threshold_bound houseComputable signStartComputable,
    computable_uniform_window_bound houseComputable,
    oscillatingWindowFromBounds independence canonicalClasses bounds signAgreement⟩

end SkolemPositivityTeaching
