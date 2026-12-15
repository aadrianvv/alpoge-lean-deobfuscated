import P.Roth.C.ClassificationProofPlanStatements

/-!
# Why parity rules out dominant multiplicity seven but not six

In a residue-class expansion `∑ i, Qᵢ(m) βᵢ^m`, write `ρ` for the largest
modulus of a base and `d` for the largest polynomial degree on that circle.
The dominant multiplicity `c` counts each base on the circle with weight
`deg Qᵢ + 1`. It can exceed the number of dominant bases and fall below the recurrence order.

For a nonempty class that is neither stable nor oscillating, the root hypotheses
supply `+ρ` and another dominant base, both of degree `d ≥ 1`. Remove `+ρ`.
Conjugation pairs all remaining dominant bases, preserving each weight.
One pair contributes `2(d+1)`, and the entire remainder is even. Thus
`c ≥ 3(d+1)` and `c - (d+1)` is even. At six the three degree-one terms
exhaust the count; at seven the same three would leave an unpaired unit.
The count-six sign analysis is a separate step.

Source · project-03 · P.M56468 (Alpöge, Anonymous and Claude). This adaptation
retains all four theorem types. It uses involutivity to keep the partners away
from `+ρ` and separates the lower bound from the parity obstruction.
Reversible reading: `Edition/P/Roth/D/DominantCountParity.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

variable {size : ℕ} {β : Fin size → ℂ} {Q : Fin size → ℂ[X]}

-- Project 03 · P.M56468 · lines 11–15 · adapted
theorem memDominantIndicesOfBaseEqModulus {i : Fin size}
    (baseEqRadius : β i = (dominantModulus2 β : ℂ)) : i ∈ maximalModulusIndices β := by
  have radiusNonneg : 0 ≤ dominantModulus2 β := NNReal.coe_nonneg _
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [baseEqRadius, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg radiusNonneg]

-- Project 03 · P.M56468 · lines 17–34 · adapted
theorem conjugateNeSelfOfOtherDominantBase (distinct : Function.Injective β)
    (nondegenerate : hasNondegenerateBases β) {i₀ i : Fin size}
    (realRoot : β i₀ = (dominantModulus2 β : ℂ))
    (dominant : i ∈ maximalModulusIndices β) (other : i ≠ i₀) :
    starRingEnd ℂ (β i) ≠ β i := by
  intro fixedByConjugation
  have imaginaryPartZero : (β i).im = 0 := by
    have oppositeImaginaryParts := congrArg Complex.im fixedByConjugation
    simp only [Complex.conj_im] at oppositeImaginaryParts
    linarith
  have realBase : β i = ((β i).re : ℂ) :=
    Complex.ext (by simp) (by simp [imaginaryPartZero])
  have radiusNonneg : 0 ≤ dominantModulus2 β := NNReal.coe_nonneg _
  have absRealPart : |(β i).re| = dominantModulus2 β := by
    have normEqRadius := (Finset.mem_filter.mp dominant).2
    rw [realBase, Complex.norm_real, Real.norm_eq_abs] at normEqRadius
    exact normEqRadius
  -- The only real points on the circle are +ρ (already taken) and −ρ
  -- (whose ratio to +ρ would have square one).
  rcases (abs_eq radiusNonneg).mp absRealPart with positive | negative
  · have sameBase : β i = β i₀ := by rw [realBase, positive, realRoot]
    exact other (distinct sameBase)
  · have radiusNonzero : (dominantModulus2 β : ℂ) ≠ 0 := realRoot ▸ nondegenerate.1 i₀
    have oppositeRatio : β i / β i₀ = -1 := by
      rw [realBase, negative, realRoot, Complex.ofReal_neg, neg_div, div_self radiusNonzero]
    apply nondegenerate.2 i i₀ other 2 two_pos
    rw [oppositeRatio]
    norm_num

-- Project 03 · P.M56468 · lines 36–88 · adapted
theorem dominantMultiplicityLowerBoundAndParity (distinct : Function.Injective β)
    (nondegenerate : hasNondegenerateBases β)
    (conjugateClosed : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin size} (realRoot : β i₀ = (dominantModulus2 β : ℂ))
    (realDegree : (Q i₀).natDegree = maximalDominantDegree β Q)
    (secondDominant : j ∈ maximalModulusIndices β)
    (secondBase : β j ≠ (dominantModulus2 β : ℂ))
    (secondDegree : (Q j).natDegree = maximalDominantDegree β Q) :
    3 * maximalDominantDegree β Q + 3 ≤ dominantMultiplicitySum β Q ∧
      Even (dominantMultiplicitySum β Q - (maximalDominantDegree β Q + 1)) := by
  classical
  let remaining := (maximalModulusIndices β).erase i₀
  have splitCount : dominantMultiplicitySum β Q =
      (maximalDominantDegree β Q + 1) + ∑ i ∈ remaining, ((Q i).natDegree + 1) := by
    rw [← realDegree]
    exact (Finset.add_sum_erase _ _ (memDominantIndicesOfBaseEqModulus realRoot)).symm

  -- Conjugating twice recovers the base, hence its index by injectivity.
  choose partner partnerSpec using conjugateClosed
  have partnerInvolutive : Function.Involutive partner := by
    intro i
    apply distinct
    rw [(partnerSpec (partner i)).1, (partnerSpec i).1, Complex.conj_conj]
  have fixesRealRoot : partner i₀ = i₀ := by
    apply distinct
    rw [(partnerSpec i₀).1, realRoot, Complex.conj_ofReal]
  have partnerDegree (i : Fin size) : (Q (partner i)).natDegree = (Q i).natDegree := by
    rw [(partnerSpec i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _

  -- Restrict the involution to the remaining circle. There are no fixed points.
  have partnerRemaining : ∀ i ∈ remaining, partner i ∈ remaining := by
    intro i member
    obtain ⟨other, dominant⟩ := Finset.mem_erase.mp member
    have partnerOther : partner i ≠ i₀ := by
      intro landsOnRealRoot
      exact other (partnerInvolutive.injective (landsOnRealRoot.trans fixesRealRoot.symm))
    refine Finset.mem_erase.mpr ⟨partnerOther, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [(partnerSpec i).1, Complex.norm_conj]
    exact (Finset.mem_filter.mp dominant).2
  have partnerDifferent : ∀ i ∈ remaining, partner i ≠ i := by
    intro i member fixedIndex
    obtain ⟨other, dominant⟩ := Finset.mem_erase.mp member
    apply conjugateNeSelfOfOtherDominantBase distinct nondegenerate realRoot dominant other
    rw [← (partnerSpec i).1, fixedIndex]

  -- One specified pair has maximal degree on both sides.
  have secondRemaining : j ∈ remaining :=
    Finset.mem_erase.mpr ⟨fun equal => secondBase (by rw [equal, realRoot]), secondDominant⟩
  have pairIncluded : ({j, partner j} : Finset (Fin size)) ⊆ remaining := by
    intro i member
    rcases Finset.mem_insert.mp member with rfl | singleton
    · exact secondRemaining
    · rw [Finset.mem_singleton.mp singleton]
      exact partnerRemaining j secondRemaining
  have pairLowerBound : 2 * (maximalDominantDegree β Q + 1) ≤
      ∑ i ∈ remaining, ((Q i).natDegree + 1) := by
    calc
      2 * (maximalDominantDegree β Q + 1)
          = ∑ i ∈ ({j, partner j} : Finset (Fin size)), ((Q i).natDegree + 1) := by
            rw [Finset.sum_pair (partnerDifferent j secondRemaining).symm,
              partnerDegree, secondDegree, two_mul]
      _ ≤ ∑ i ∈ remaining, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset pairIncluded

  -- Every pair, including those of smaller degree, cancels in ℤ/2ℤ.
  have evenRemainder : Even (∑ i ∈ remaining, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => partner i) (fun i _ => ?_)
      (fun i member _ => partnerDifferent i member)
      (fun i member => partnerRemaining i member) (fun i _ => partnerInvolutive i)
    rw [partnerDegree]
    exact CharTwo.add_self_eq_zero _
  rw [splitCount, Nat.add_sub_cancel_left]
  exact ⟨by omega, evenRemainder⟩

-- Project 03 · P.M56468 · lines 90–97 · adapted
theorem lowMultiplicityDichotomyFromCanonical : CriticalCountFromCanonical := by
  intro canonicalClasses realDominantRoot complexDominantRoot
    order height coefficients sequence recurrence residue residueInRange
    size bases polynomials classForm nonempty notStable notOscillating
  obtain ⟨_, nondegenerate, conjugateClosed⟩ :=
    canonicalClasses order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm
  obtain ⟨i₀, realRoot, realDegree⟩ :=
    realDominantRoot order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm nonempty notOscillating
  obtain ⟨degreePositive, j, secondDominant, secondBase, secondDegree⟩ :=
    complexDominantRoot order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm nonempty notStable notOscillating
  obtain ⟨lowerBound, evenRemainder⟩ :=
    dominantMultiplicityLowerBoundAndParity classForm.1 nondegenerate conjugateClosed
      realRoot realDegree secondDominant secondBase secondDegree
  have atLeastSix : 6 ≤ dominantMultiplicitySum bases polynomials := by omega
  have notSeven : dominantMultiplicitySum bases polynomials ≠ 7 := by
    intro seven
    -- At count seven the lower bound forces d = 1, but 7 - (1 + 1) is odd.
    have degreeOne : maximalDominantDegree bases polynomials = 1 := by omega
    obtain ⟨half, twiceHalf⟩ := evenRemainder
    rw [seven, degreeOne] at twiceHalf
    omega
  exact ⟨atLeastSix, notSeven⟩

end SkolemPositivityTeaching
