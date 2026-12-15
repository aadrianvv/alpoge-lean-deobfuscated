import P.Roth.S.StableClassTrigCriteria
import SkolemPositivity.DominantMultiplicityParity

/-!
# The trigonometric expression at dominant count six

Take a positive real dominant base and a different dominant base of the
largest polynomial degree. The latter brings its conjugate with it.
If the degree is positive and the count (degree plus one per base) is
six, these three polynomials must all be linear. They exhaust the count.

Let `ρ` be the largest modulus, `l = βⱼ / ρ`, `A` the real leading
coefficient, and `b` the leading coefficient at `βⱼ`. Nonoscillation
forces `A ≥ 2*‖b‖` by density of the powers of `l`; strict inequality
would force stability. At equality the unit phase `z` makes `b*z = -A/2`.
Writing `w = l^m/z`, the normalized dominant expression becomes

`(A*x + C) * (1 - w.re) + B*w.im + g₀`.

Here a positive offset `g₀`, or a zero offset with no sine term, would
again force stability. Excluding the critical case leaves either a
negative offset or a zero offset with `|B| ≥ 7*A`. Quantitative gaps are
proved separately in `CriticalClassParameterBounds`.

Source · project-03 · P.M70155, Alpöge–Anonymous–Claude. All six theorem
types are unchanged. The real-variable stability criteria from P.M50804
remain imported. The reversible draft is
`Edition/P/Roth/D/DominantTripleNormalForm.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

-- Project 03 · P.M70155 · lines 12–57 · adapted
theorem dominantTripleOfCountSix (distinct : Function.Injective β)
    (nondegenerate : hasNondegenerateBases β)
    (paired : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (realBase : β i₀ = (dominantModulus2 β : ℂ))
    (realDegree : (Q i₀).natDegree = maximalDominantDegree β Q) (dominantJ : j ∈ maximalModulusIndices β)
    (otherBase : β j ≠ (dominantModulus2 β : ℂ)) (otherDegree : (Q j).natDegree = maximalDominantDegree β Q)
    (positiveDegree : 1 ≤ maximalDominantDegree β Q) (countSix : dominantMultiplicitySum β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ maximalModulusIndices β = {i₀, j, j'} ∧ maximalDominantDegree β Q = 1 := by
  classical
  have countLower :=
    (dominantMultiplicityLowerBoundAndParity distinct nondegenerate paired realBase realDegree
      dominantJ otherBase otherDegree).1
  have maximalDegreeOne : maximalDominantDegree β Q = 1 := by omega
  obtain ⟨j', pairedBase, pairedPolynomial⟩ := paired j
  have jNotReal : j ≠ i₀ := fun sameIndex => otherBase (sameIndex ▸ realBase)
  have partnerNotReal : j' ≠ i₀ := by
    intro sameIndex
    apply otherBase
    have conjugateEq := congrArg (starRingEnd ℂ) (pairedBase.symm.trans (congrArg β sameIndex))
    rw [Complex.conj_conj, realBase, Complex.conj_ofReal] at conjugateEq
    exact conjugateEq
  have partnerNotJ : j' ≠ j := by
    intro sameIndex
    apply conjugateNeSelfOfOtherDominantBase distinct nondegenerate realBase dominantJ jNotReal
    rw [← pairedBase, sameIndex]
  have dominantPartner : j' ∈ maximalModulusIndices β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pairedBase, Complex.norm_conj]
    exact (Finset.mem_filter.mp dominantJ).2
  have partnerDegree : (Q j').natDegree = (Q j).natDegree := by
    rw [pairedPolynomial, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]

  -- The three distinct indices already account for all six units of degree cost.
  have tripleIncluded : ({i₀, j, j'} : Finset (Fin s)) ⊆ maximalModulusIndices β := by
    intro i member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact memDominantIndicesOfBaseEqModulus realBase
    · exact dominantJ
    · exact dominantPartner
  have tripleCount : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [jNotReal.symm, partnerNotReal.symm]),
      Finset.sum_pair partnerNotJ.symm, partnerDegree]
    omega
  have isTriple : maximalModulusIndices β = {i₀, j, j'} := by
    refine Finset.Subset.antisymm ?_ tripleIncluded
    intro i dominant
    by_contra outside
    have countWithExtra :
        ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
          dominantMultiplicitySum β Q :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset dominant tripleIncluded)
    rw [Finset.sum_insert outside, tripleCount, countSix] at countWithExtra
    omega
  exact ⟨j', pairedBase, pairedPolynomial, jNotReal, partnerNotReal, partnerNotJ,
    isTriple, maximalDegreeOne⟩

-- Project 03 · P.M70155 · lines 59–64 · adapted
/-- A conjugate pair contributes twice the real part of either term. -/
theorem realSumOfConjugateTriple {i₀ j j' : Fin s} (jNotReal : j ≠ i₀)
    (partnerNotReal : j' ≠ i₀) (partnerNotJ : j' ≠ j)
    (T : Fin s → ℂ) (paired : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [jNotReal.symm, partnerNotReal.symm]),
    Finset.sum_pair partnerNotJ.symm, paired, Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

-- Project 03 · P.M70155 · lines 66–69 · adapted
theorem evaluateLinearPolynomial {P : ℂ[X]} (degreeAtMostOne : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degreeAtMostOne)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

-- Project 03 · P.M70155 · lines 71–96 · adapted
theorem dominantPartFromLinearTriple {i₀ j j' : Fin s} (radiusNe : dominantModulus2 β ≠ 0)
    (realBase : β i₀ = (dominantModulus2 β : ℂ)) (pairedBase : β j' = starRingEnd ℂ (β j))
    (pairedPolynomial : Q j' = (Q j).map (starRingEnd ℂ)) (jNotReal : j ≠ i₀)
    (partnerNotReal : j' ≠ i₀) (partnerNotJ : j' ≠ j)
    (isTriple : maximalModulusIndices β = {i₀, j, j'}) (realLinear : (Q i₀).natDegree ≤ 1)
    (otherLinear : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    realDominantPart β Q x m = dominantModulus2 β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus2 β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / dominantModulus2 β) ^ m).re)) := by
  set ρ := dominantModulus2 β
  set l := β j / (ρ : ℂ) with l_def
  have baseAsRadiusTimesRotation : β j = (ρ : ℂ) * l := by
    rw [l_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr radiusNe)]
  have mappedLinear : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have pairedValues : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [pairedPolynomial, pairedBase, evaluateLinearPolynomial mappedLinear,
      evaluateLinearPolynomial otherLinear, coeff_map, coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold realDominantPart
  rw [isTriple]
  refine (realSumOfConjugateTriple jNotReal partnerNotReal partnerNotJ
    (fun i => (Q i).eval (x : ℂ) * β i ^ m) pairedValues).trans ?_
  -- Extract the common radius power, then collect the linear and constant terms.
  simp only [realBase, baseAsRadiusTimesRotation, evaluateLinearPolynomial realLinear,
    evaluateLinearPolynomial otherLinear, mul_pow, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

-- Project 03 · P.M70155 · lines 98–115 · adapted
theorem dominantLeadFromLinearTriple {i₀ j j' : Fin s} (radiusNe : dominantModulus2 β ≠ 0)
    (realBase : β i₀ = (dominantModulus2 β : ℂ)) (pairedBase : β j' = starRingEnd ℂ (β j))
    (pairedPolynomial : Q j' = (Q j).map (starRingEnd ℂ)) (jNotReal : j ≠ i₀)
    (partnerNotReal : j' ≠ i₀) (partnerNotJ : j' ≠ j)
    (isTriple : maximalModulusIndices β = {i₀, j, j'}) (degreeOne : maximalDominantDegree β Q = 1) (m : ℕ) :
    dominantLead2 β Q m = dominantModulus2 β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus2 β) ^ m).re) := by
  set ρ := dominantModulus2 β
  set l := β j / (ρ : ℂ) with l_def
  have baseAsRadiusTimesRotation : β j = (ρ : ℂ) * l := by
    rw [l_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr radiusNe)]
  have pairedLeads : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [pairedPolynomial, pairedBase, coeff_map, map_mul, map_pow]
  unfold dominantLead2
  rw [isTriple, degreeOne]
  refine (realSumOfConjugateTriple jNotReal partnerNotReal partnerNotJ
    (fun i => (Q i).coeff 1 * β i ^ m) pairedLeads).trans ?_
  simp only [realBase, baseAsRadiusTimesRotation, mul_pow, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

-- Project 03 · P.M70155 · lines 117–231 · adapted
theorem criticalClassNormalForm (distinct : Function.Injective β) (nondegenerate : hasNondegenerateBases β)
    (paired : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (realBase : β i₀ = (dominantModulus2 β : ℂ))
    (realDegree : (Q i₀).natDegree = maximalDominantDegree β Q) (dominantJ : j ∈ maximalModulusIndices β)
    (otherBase : β j ≠ (dominantModulus2 β : ℂ)) (otherDegree : (Q j).natDegree = maximalDominantDegree β Q)
    (positiveDegree : 1 ≤ maximalDominantDegree β Q) (countSix : dominantMultiplicitySum β Q = 6)
    (notCritical : ¬IsCriticalClass2 7 β Q) (notStable : ¬IsStableClass2 β Q)
    (notOscillating : ¬IsOscillatingClass2 β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / dominantModulus2 β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / dominantModulus2 β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), realDominantPart β Q x m = dominantModulus2 β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / dominantModulus2 β) ^ m / z).re) +
            -2 * c.im * ((β j / dominantModulus2 β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  -- Lines 138–161. Isolate the triple and divide by the positive radius.
  obtain ⟨j', pairedBase, pairedPolynomial, jNotReal, partnerNotReal, partnerNotJ, isTriple, degreeOne⟩ :=
    dominantTripleOfCountSix distinct nondegenerate paired realBase realDegree dominantJ otherBase
      otherDegree positiveDegree countSix
  have radiusNe : dominantModulus2 β ≠ 0 :=
    fun zero => nondegenerate.1 i₀ (by rw [realBase, zero, Complex.ofReal_zero])
  have radiusPos : 0 < dominantModulus2 β :=
    lt_of_le_of_ne (NNReal.coe_nonneg _) radiusNe.symm
  have tripleFormula := dominantPartFromLinearTriple radiusNe realBase pairedBase pairedPolynomial
    jNotReal partnerNotReal partnerNotJ isTriple (realDegree.trans degreeOne).le (otherDegree.trans degreeOne).le
  have leadingFormula := dominantLeadFromLinearTriple radiusNe realBase pairedBase pairedPolynomial
    jNotReal partnerNotReal partnerNotJ isTriple degreeOne
  set ρ := dominantModulus2 β
  set l := β j / (ρ : ℂ)
  obtain ⟨i', conjugateRealBase, conjugateRealPolynomial⟩ := paired i₀
  have fixedRealIndex : i' = i₀ := distinct (by rw [conjugateRealBase, realBase, Complex.conj_ofReal])
  have realPolynomialFixed : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by
    rw [← conjugateRealPolynomial, fixedRealIndex]
  have nonzeroLead : (Q j).coeff 1 ≠ 0 := by
    have degreeJ : (Q j).natDegree = 1 := otherDegree.trans degreeOne
    have notZero : Q j ≠ 0 := fun zero => by simp [zero] at degreeJ
    have lead := leadingCoeff_ne_zero.mpr notZero
    rwa [leadingCoeff, degreeJ] at lead
  have unitRotation : ‖l‖ = 1 := by
    unfold l ρ
    rw [norm_div, (Finset.mem_filter.mp dominantJ).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos radiusPos, div_self radiusNe]
  have nontorsionRotation (n : ℕ) (positive : 0 < n) : l ^ n ≠ 1 := by
    unfold l ρ
    rw [← realBase]
    exact nondegenerate.2 j i₀ jNotReal n positive

  -- Lines 162–174. The exact equality is forced from opposite sides:
  -- density plus nonoscillation gives ≥; failure of stability gives ≤.
  have normalizedLeadNonnegative (m : ℕ) :
      0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    have leadNonnegative : 0 ≤ dominantLead2 β Q m :=
      not_lt.mp (fun negative => notOscillating ⟨m, negative⟩)
    rw [leadingFormula m] at leadNonnegative
    exact (mul_nonneg_iff_of_pos_left (pow_pos radiusPos m)).mp leadNonnegative
  have slopeAtBoundary : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    have lower := two_norm_le_of_nonneg_rotation unitRotation nontorsionRotation normalizedLeadNonnegative
    refine le_antisymm ?_ lower
    by_contra tooLarge
    obtain ⟨X, nonnegative⟩ := eventually_nonneg_of_strict (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) unitRotation (not_le.mp tooLarge)
    exact notStable ⟨X, fun x past m => by
      rw [tripleFormula x m]
      exact mul_nonneg (pow_nonneg radiusPos.le m) (nonnegative x past m)⟩
  refine ⟨j', pairedBase, pairedPolynomial, realPolynomialFixed, nonzeroLead, slopeAtBoundary,
    unitRotation, nontorsionRotation, ?_⟩

  -- Lines 175–204. Rotate the leading coefficient onto the negative real
  -- axis. The other coefficients then give B, C and the offset g₀.
  intro A z c slopeDef phaseDef phaseConstantDef
  have leadNorm : ‖(Q j).coeff 1‖ = A / 2 := by rw [slopeDef, slopeAtBoundary]; ring
  have slopePos : 0 < A := by
    rw [slopeDef, slopeAtBoundary]
    exact mul_pos two_pos (norm_pos_iff.mpr nonzeroLead)
  have slopeCastNe : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr slopePos.ne'
  have twoNorm : ‖(-2 : ℂ)‖ = 2 := by simp
  have unitPhase : ‖z‖ = 1 := by
    rw [phaseDef, norm_div, norm_mul, twoNorm, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos slopePos, leadNorm]
    field_simp
  have phaseNe : z ≠ 0 := by
    intro zero
    rw [zero, norm_zero] at unitPhase
    exact zero_ne_one unitPhase
  have leadTimesConjugate :
      (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', leadNorm, Complex.ofReal_pow]
  have rotatedLead : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc
      (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
        rw [phaseDef]
        ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [leadTimesConjugate]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
        rw [div_eq_iff slopeCastNe]
        push_cast
        ring

  let sineWeight := -2 * c.im
  let cosineWeight := -2 * c.re
  let offset := ((Q i₀).coeff 0).re + 2 * c.re
  have expansion (x : ℝ) (m : ℕ) : realDominantPart β Q x m = ρ ^ m *
      ((A * x + cosineWeight) * (1 - (l ^ m / z).re) +
        sineWeight * (l ^ m / z).im + offset) := by
    have insertPhase (b : ℂ) : b * l ^ m = (b * z) * (l ^ m / z) := by field_simp
    rw [tripleFormula x m, insertPhase ((Q j).coeff 1), insertPhase ((Q j).coeff 0),
      rotatedLead, ← phaseConstantDef, Complex.re_ofReal_mul, Complex.mul_re, ← slopeDef]
    unfold sineWeight cosineWeight offset
    ring

  -- Lines 205–231. The normalized phase is on the unit circle. Use its
  -- argument in the stability criterion and eliminate the favorable cases.
  have phaseOnCircle (m : ℕ) : ‖l ^ m / z‖ = 1 := by
    rw [norm_div, norm_pow, unitRotation, one_pow, unitPhase, div_one]
  have stableOfFavorableOffset (favorable : 0 < offset ∨ (offset = 0 ∧ sineWeight = 0)) :
      IsStableClass2 β Q := by
    obtain ⟨X, nonnegative⟩ := eventually_nonneg_trig_form (C := cosineWeight) slopePos favorable
    refine ⟨X, ?_⟩
    intro x past m
    have shiftedPhaseNe : l ^ m / z ≠ 0 := by
      intro zero
      have unit := phaseOnCircle m
      rw [zero, norm_zero] at unit
      exact zero_ne_one unit
    have cosine := Complex.cos_arg shiftedPhaseNe
    have sine := Complex.sin_arg (l ^ m / z)
    rw [phaseOnCircle m, div_one] at cosine sine
    rw [expansion x m]
    refine mul_nonneg (pow_nonneg radiusPos.le m) ?_
    have atAngle := nonnegative x past (Complex.arg (l ^ m / z))
    rwa [cosine, sine] at atAngle
  refine ⟨unitPhase, slopePos, ?_, expansion⟩
  change offset < 0 ∨ (offset = 0 ∧ 7 * A ≤ |sineWeight|)
  have nonpositiveOffset : offset ≤ 0 :=
    not_lt.mp fun positive => notStable (stableOfFavorableOffset (Or.inl positive))
  rcases lt_or_eq_of_le nonpositiveOffset with negative | zero
  · exact Or.inl negative
  · refine Or.inr ⟨zero, not_lt.mp fun smallSine => ?_⟩
    by_cases noSine : sineWeight = 0
    · exact notStable (stableOfFavorableOffset (Or.inr ⟨zero, noSine⟩))
    · exact notCritical ⟨l, z, A, sineWeight, cosineWeight, unitRotation, unitPhase, slopePos,
        abs_pos.mpr noSine, smallSine, fun x m => by rw [expansion x m, zero, add_zero]⟩

end SkolemPositivityTeaching
