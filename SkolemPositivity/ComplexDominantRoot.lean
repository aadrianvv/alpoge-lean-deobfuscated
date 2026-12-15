import P.Roth.C.ClassificationProofPlanStatements

/-!
# A second maximal-degree term when stability fails

Let `ρ` be the largest modulus and `d` the largest polynomial degree among
terms with modulus `ρ`. If the leading expression never goes negative,
`d = 0` would give stability immediately. For `d > 0), suppose every
maximal-degree term at this modulus has base `+ρ`. Distinctness leaves just
one such term. Conjugation fixes that term, so its leading coefficient is
real; nonoscillation at index zero and nonvanishing make it positive.

The other terms, including the leading polynomial after removing its top
monomial, are bounded by `M * x^(d-1) * ρ^m` for `x ≥ 1`. The top monomial
dominates this uniformly in `m` once `x ≥ M / c`, again giving stability.
Thus there is another maximal-degree base different from `+ρ`. This alone
does not exclude `-ρ`; the later count argument uses nondegeneracy for that.

Source · project-03 · P.M96673. All three theorem types are unchanged. The
adaptation separates the common remainder scale and the uniform comparison.
The reversible draft is `Edition/P/Roth/C/ComplexDominantRootExistence.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M96673 · lines 9–16 · adapted
theorem polynomialNormLeCoefficientSum {polynomial : ℂ[X]} {d : ℕ}
    (degreeBelow : polynomial.natDegree < d) {x : ℝ} (oneLeX : 1 ≤ x) :
    ‖polynomial.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range d, ‖polynomial.coeff k‖) * x ^ (d - 1) := by
  rw [eval_eq_sum_range' degreeBelow, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k member
  have exponentBound : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp member)
  have nonnegativeX : 0 ≤ x := zero_le_one.trans oneLeX
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg nonnegativeX]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ oneLeX exponentBound) (norm_nonneg _)

-- Project 03 · P.M96673 · lines 18–148 · adapted
theorem anotherTopBaseOfNonstableNonoscillating {size : ℕ}
    {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    (distinct : Function.Injective bases) (nonzeroBases : ∀ i, bases i ≠ 0)
    (nonzeroPolynomials : ∀ i, polynomials i ≠ 0) (nonempty : 0 < size)
    (conjugates : ∀ i, ∃ j, bases j = starRingEnd ℂ (bases i) ∧
      polynomials j = (polynomials i).map (starRingEnd ℂ))
    (notStable : ¬ IsStableClass2 bases polynomials)
    (notOscillating : ¬ IsOscillatingClass2 bases polynomials) :
    1 ≤ maximalDominantDegree bases polynomials ∧ ∃ j ∈ maximalModulusIndices bases,
      bases j ≠ (dominantModulus2 bases : ℂ) ∧
        (polynomials j).natDegree = maximalDominantDegree bases polynomials := by
  classical
  let radius := dominantModulus2 bases
  let dominant := maximalModulusIndices bases
  let d := maximalDominantDegree bases polynomials
  change 1 ≤ d ∧ ∃ j ∈ dominant, bases j ≠ (radius : ℂ) ∧ (polynomials j).natDegree = d
  have leadingPartNonnegative (m : ℕ) : 0 ≤ dominantLead2 bases polynomials m :=
    not_lt.mp (fun negative => notOscillating ⟨m, negative⟩)
  have modulusAtDominant (i : Fin size) (member : i ∈ dominant) : ‖bases i‖ = radius :=
    (Finset.mem_filter.mp member).2
  obtain ⟨largestByNorm, _, normSup⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, nonempty⟩, Finset.mem_univ _⟩ fun i => ‖bases i‖₊
  have largestByNormMember : largestByNorm ∈ dominant := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold dominantModulus2
    rw [normSup]
    exact (coe_nnnorm _).symm
  have radiusPositive : 0 < radius := by
    rw [← modulusAtDominant largestByNorm largestByNormMember]
    exact norm_pos_iff.mpr (nonzeroBases largestByNorm)
  obtain ⟨topIndex, topMember, topDegree⟩ := Finset.exists_mem_eq_sup dominant
    ⟨largestByNorm, largestByNormMember⟩ fun i => (polynomials i).natDegree
  change d = (polynomials topIndex).natDegree at topDegree
  have dominantDegreeBound (i : Fin size) (member : i ∈ dominant) :
      (polynomials i).natDegree ≤ d :=
    Finset.le_sup (f := fun i => (polynomials i).natDegree) member

  -- Degree zero would make the two sign tests look at the same expression.
  have positiveDegree : 1 ≤ d := by
    by_contra notPositiveDegree
    have degreeZero : d = 0 := by omega
    refine notStable ⟨0, fun x _ m => ?_⟩
    have dominantPartEqualsLead :
        realDominantPart bases polynomials x m = dominantLead2 bases polynomials m := by
      change (∑ i ∈ dominant, (polynomials i).eval (x : ℂ) * bases i ^ m).re =
        (∑ i ∈ dominant, (polynomials i).coeff d * bases i ^ m).re
      rw [degreeZero]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i member
      have constant : (polynomials i).natDegree = 0 := by
        have degreeLe := dominantDegreeBound i member
        omega
      rw [eq_C_of_natDegree_eq_zero constant, eval_C, coeff_C_zero]
    rw [dominantPartEqualsLead]
    exact leadingPartNonnegative m
  refine ⟨positiveDegree, ?_⟩
  by_contra noOtherTopBase
  have topBaseMustBeRadius (i : Fin size) (member : i ∈ dominant)
      (hasTopDegree : (polynomials i).natDegree = d) : bases i = (radius : ℂ) := by
    by_contra differentFromRadius
    exact noOtherTopBase ⟨i, member, differentFromRadius, hasTopDegree⟩
  have topBase : bases topIndex = (radius : ℂ) :=
    topBaseMustBeRadius topIndex topMember topDegree.symm
  let otherDominant := dominant.erase topIndex
  have lowerDegree (i : Fin size) (member : i ∈ otherDominant) :
      (polynomials i).natDegree < d := by
    obtain ⟨otherIndex, dominantMember⟩ := Finset.mem_erase.mp member
    refine lt_of_le_of_ne (dominantDegreeBound i dominantMember) ?_
    intro sameDegree
    exact otherIndex (distinct ((topBaseMustBeRadius i dominantMember sameDegree).trans topBase.symm))

  -- Since the base +ρ is real, its conjugate partner is the same index.
  obtain ⟨partner, partnerBase, partnerPolynomial⟩ := conjugates topIndex
  have partnerIsTop : partner = topIndex := distinct (by rw [partnerBase, topBase, Complex.conj_ofReal])
  rw [partnerIsTop] at partnerPolynomial
  let leading := (polynomials topIndex).coeff d
  have leadingReal : (leading.re : ℂ) = leading := by
    rw [← Complex.conj_eq_iff_re]
    have sameCoefficient := congrArg (fun P => P.coeff d) partnerPolynomial.symm
    simpa only [coeff_map] using sameCoefficient
  have leadingNonzero : leading ≠ 0 := by
    change (polynomials topIndex).coeff d ≠ 0
    rw [topDegree]
    exact leadingCoeff_ne_zero.mpr (nonzeroPolynomials topIndex)
  have leadingAtZero : dominantLead2 bases polynomials 0 = leading.re := by
    change (∑ i ∈ dominant, (polynomials i).coeff d * bases i ^ (0 : ℕ)).re = leading.re
    rw [← Finset.add_sum_erase _ _ topMember]
    have otherLeadingTermsZero : ∑ i ∈ otherDominant,
        (polynomials i).coeff d * bases i ^ (0 : ℕ) = 0 :=
      Finset.sum_eq_zero fun i member => by
        rw [coeff_eq_zero_of_natDegree_lt (lowerDegree i member), zero_mul]
    change (((polynomials topIndex).coeff d * bases topIndex ^ (0 : ℕ)) +
      ∑ i ∈ otherDominant, (polynomials i).coeff d * bases i ^ (0 : ℕ)).re = leading.re
    rw [otherLeadingTermsZero, pow_zero, mul_one, add_zero]
  have leadingPositive : 0 < leading.re := by
    have nonnegative := leadingPartNonnegative 0
    rw [leadingAtZero] at nonnegative
    refine lt_of_le_of_ne nonnegative (fun zero => leadingNonzero ?_)
    rw [← leadingReal, ← zero, Complex.ofReal_zero]

  -- Remove just the top monomial. Every remaining polynomial has degree < d.
  obtain ⟨tail, tailDef⟩ : ∃ tail, (polynomials topIndex).eraseLead = tail := ⟨_, rfl⟩
  have tailDegree : tail.natDegree < d := by
    have erasedDegree := eraseLead_natDegree_le (polynomials topIndex)
    rw [tailDef, ← topDegree] at erasedDegree
    omega
  have separateTopMonomial : polynomials topIndex = tail + C leading * X ^ d := by
    have decomposition := eraseLead_add_C_mul_X_pow (polynomials topIndex)
    rw [tailDef, leadingCoeff, ← topDegree] at decomposition
    exact decomposition.symm
  let coefficientMass (P : ℂ[X]) : ℝ := ∑ k ∈ Finset.range d, ‖P.coeff k‖
  let errorConstant := coefficientMass tail + ∑ i ∈ otherDominant, coefficientMass (polynomials i)

  -- The factor ρ^m is common to the leading term and to the error bound.
  apply notStable
  refine ⟨max 1 (errorConstant / leading.re), ?_⟩
  intro x beyondCutoff m
  have oneLeX : 1 ≤ x := (le_max_left _ _).trans beyondCutoff
  have errorConstantLe : errorConstant ≤ x * leading.re :=
    (div_le_iff₀ leadingPositive).mp ((le_max_right _ _).trans beyondCutoff)
  let commonScale := x ^ (d - 1) * radius ^ m
  have scaleNonnegative : 0 ≤ commonScale :=
    mul_nonneg (pow_nonneg (zero_le_one.trans oneLeX) _) (pow_nonneg radiusPositive.le _)
  have boundTerm (P : ℂ[X]) (degreeBelow : P.natDegree < d) (i : Fin size)
      (member : i ∈ dominant) :
      ‖P.eval (x : ℂ) * bases i ^ m‖ ≤ coefficientMass P * commonScale := by
    rw [norm_mul, norm_pow, modulusAtDominant i member]
    simpa only [coefficientMass, commonScale, mul_assoc] using
      mul_le_mul_of_nonneg_right (polynomialNormLeCoefficientSum degreeBelow oneLeX)
        (pow_nonneg radiusPositive.le m)
  let errorTerm :=
    tail.eval (x : ℂ) * bases topIndex ^ m +
      ∑ i ∈ otherDominant, (polynomials i).eval (x : ℂ) * bases i ^ m
  have otherTermsBound :
      ‖∑ i ∈ otherDominant, (polynomials i).eval (x : ℂ) * bases i ^ m‖ ≤
        (∑ i ∈ otherDominant, coefficientMass (polynomials i)) * commonScale := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i member
    exact boundTerm (polynomials i) (lowerDegree i member) i (Finset.mem_of_mem_erase member)
  have errorBound : ‖errorTerm‖ ≤ errorConstant * commonScale := by
    unfold errorTerm errorConstant
    rw [add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (boundTerm tail tailDegree topIndex topMember) otherTermsBound)
  have dominantSumDecomposed :
      ∑ i ∈ dominant, (polynomials i).eval (x : ℂ) * bases i ^ m =
        ((x ^ d * radius ^ m : ℝ) : ℂ) * leading + errorTerm := by
    unfold errorTerm
    rw [← Finset.add_sum_erase _ _ topMember, separateTopMonomial, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, topBase]
    push_cast
    ring
  have errorRealLower : -(errorConstant * commonScale) ≤ errorTerm.re :=
    (neg_le_neg errorBound).trans (abs_le.mp (Complex.abs_re_le_norm errorTerm)).1
  have topTermDominates :
      errorConstant * commonScale ≤ (x ^ d * radius ^ m) * leading.re := by
    have splitPower : x ^ d = x ^ (d - 1) * x := (pow_sub_one_mul (by omega) x).symm
    calc
      _ ≤ (x * leading.re) * commonScale :=
        mul_le_mul_of_nonneg_right errorConstantLe scaleNonnegative
      _ = _ := by
        rw [splitPower]
        unfold commonScale
        ring
  change 0 ≤ (∑ i ∈ dominant, (polynomials i).eval (x : ℂ) * bases i ^ m).re
  rw [dominantSumDecomposed, Complex.add_re, Complex.re_ofReal_mul]
  linarith only [errorRealLower, topTermDominates]

-- Project 03 · P.M96673 · lines 150–153 · adapted
theorem complexDominantRootExistsFromCanonicity (canonical : ClassFormCanonical) :
    ComplexDominantRootExists := by
  intro order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm nonempty notStable notOscillating
  have conjugates := (canonical order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm).2.2
  obtain ⟨distinct, nonzeroBases, nonzeroPolynomials, _⟩ := classForm
  exact anotherTopBaseOfNonstableNonoscillating distinct nonzeroBases nonzeroPolynomials nonempty
    conjugates notStable notOscillating

end SkolemPositivityTeaching
