import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.CoefficientIndependence

/-!
# The dominant part is intrinsic and real

The dominant part depends on the set of pairs (base, coefficient polynomial),
not on the enumeration of those pairs. Exponential-polynomial independence
gives a matching term in either direction between class forms of the same
subsequence. In particular, changing to a form with controlled arithmetic data
does not change the dominant part.

Conjugation has a different role: it permutes the terms of maximal modulus.
Because the polynomial is evaluated at a real argument, the paired term is
the conjugate of the original term. The complex sum is already real, before
the definition of `realDominantPart` takes its real part.

Adapted from project-03, P.M75059, with unchanged theorem types. The
adaptation separates the unordered pair sum, the two inclusions between pair
sets, and the conjugation involution. Term matching and independence use the
neighboring teaching proofs. The reversible version is
`Edition/P/Roth/D/DominantPartRepresentationInvariance.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 Polynomial

-- Project 03 · P.M75059 · lines 8–16 · adapted
theorem dominantPartAsPairSum [DecidableEq (ℂ × ℂ[X])] {size : ℕ} {bases : Fin size → ℂ}
    (polynomials : Fin size → ℂ[X]) (distinctBases : Function.Injective bases) (x : ℝ) (m : ℕ) :
    realDominantPart bases polynomials x m =
      (∑ term ∈ (Finset.univ.image fun i => (bases i, polynomials i)).filter (fun term => ‖term.1‖ =
          (((Finset.univ.image fun i => (bases i, polynomials i)).sup fun term => ‖term.1‖₊ : NNReal) : ℝ)),
        term.2.eval (x : ℂ) * term.1 ^ m).re := by
  have pairIndicesInjective : Function.Injective (fun i => (bases i, polynomials i)) :=
    fun _ _ samePair => distinctBases (congrArg Prod.fst samePair)
  -- Pull the dominant filter and the modulus supremum back to the original indices.
  -- Injectivity means the image sum does not discard any terms as duplicates.
  rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ samePair => pairIndicesInjective samePair),
    Finset.sup_image]
  rfl

-- Project 03 · P.M75059 · lines 18–34 · adapted
theorem dominantPartIndependentOfClassForm
    {sequence : ℕ → ℤ} {period residue size otherSize : ℕ}
    {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    {otherBases : Fin otherSize → ℂ} {otherPolynomials : Fin otherSize → ℂ[X]}
    (givenForm : ResidueClassExponentialForm sequence period residue bases polynomials)
    (otherForm : ResidueClassExponentialForm sequence period residue otherBases otherPolynomials)
    (x : ℝ) (m : ℕ) :
    realDominantPart bases polynomials x m = realDominantPart otherBases otherPolynomials x m := by
  classical
  -- Prove one inclusion for any ordered pair of forms, then interchange their roles.
  have pairsIncluded {firstSize secondSize : ℕ}
      {firstBases : Fin firstSize → ℂ} {firstPolynomials : Fin firstSize → ℂ[X]}
      {secondBases : Fin secondSize → ℂ} {secondPolynomials : Fin secondSize → ℂ[X]}
      (firstForm : ResidueClassExponentialForm sequence period residue firstBases firstPolynomials)
      (secondForm : ResidueClassExponentialForm sequence period residue secondBases secondPolynomials) :
      (Finset.univ.image fun i => (firstBases i, firstPolynomials i)) ⊆
        (Finset.univ.image fun j => (secondBases j, secondPolynomials j)) := by
    intro pair appears
    obtain ⟨index, _, pairEq⟩ := Finset.mem_image.mp appears
    obtain ⟨matchingIndex, equalBases, equalPolynomials⟩ :=
      existsMatchingClassTerm complexExponentialPolynomialsIndependent firstForm secondForm index
    have samePair : (secondBases matchingIndex, secondPolynomials matchingIndex) = pair :=
      (Prod.ext equalBases equalPolynomials).trans pairEq
    exact Finset.mem_image.mpr ⟨matchingIndex, Finset.mem_univ _, samePair⟩

  have equalPairSets :
      (Finset.univ.image fun i => (bases i, polynomials i)) =
        (Finset.univ.image fun j => (otherBases j, otherPolynomials j)) :=
    Finset.Subset.antisymm (pairsIncluded givenForm otherForm) (pairsIncluded otherForm givenForm)
  rw [dominantPartAsPairSum polynomials givenForm.1, dominantPartAsPairSum otherPolynomials otherForm.1,
    equalPairSets]

-- Project 03 · P.M75059 · lines 36–51 · adapted
theorem dominantSumImaginaryPartZero
    {size : ℕ} {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    (distinctBases : Function.Injective bases)
    (conjugatePairs : ∀ i, ∃ j, bases j = starRingEnd ℂ (bases i) ∧
      polynomials j = (polynomials i).map (starRingEnd ℂ)) (x : ℝ) (m : ℕ) :
    (∑ i ∈ maximalModulusIndices bases, (polynomials i).eval (x : ℂ) * bases i ^ m).im = 0 := by
  choose partner partnerData using conjugatePairs
  have partnerInvolutive : Function.Involutive partner := by
    intro i
    apply distinctBases
    rw [(partnerData (partner i)).1, (partnerData i).1, Complex.conj_conj]
  have partnerPreservesDominance (i : Fin size) (dominant : i ∈ maximalModulusIndices bases) :
      partner i ∈ maximalModulusIndices bases := by
    simp only [maximalModulusIndices, Finset.mem_filter, Finset.mem_univ, true_and] at dominant ⊢
    rw [(partnerData i).1, Complex.norm_conj, dominant]

  let summand (i : Fin size) : ℂ := (polynomials i).eval (x : ℂ) * bases i ^ m
  have partnerConjugatesSummand (i : Fin size) :
      starRingEnd ℂ (summand i) = summand (partner i) := by
    -- Evaluating at a real x commutes with conjugation of the coefficients.
    have conjugateEval :
        (polynomials i).eval₂ (starRingEnd ℂ) (x : ℂ) =
          starRingEnd ℂ ((polynomials i).eval (x : ℂ)) := by
      simpa using Polynomial.eval₂_hom (p := polynomials i) (starRingEnd ℂ) (x : ℂ)
    dsimp [summand]
    rw [(partnerData i).1, (partnerData i).2, Polynomial.eval_map, conjugateEval, map_mul, map_pow]

  -- The involution reindexes the same dominant set, so its sum is fixed.
  have dominantSumFixed :
      starRingEnd ℂ (∑ i ∈ maximalModulusIndices bases, summand i) =
        ∑ i ∈ maximalModulusIndices bases, summand i := by
    rw [map_sum]
    exact Finset.sum_nbij' partner partner partnerPreservesDominance partnerPreservesDominance
      (fun i _ => partnerInvolutive i) (fun i _ => partnerInvolutive i)
      (fun i _ => partnerConjugatesSummand i)
  exact Complex.conj_eq_iff_im.mp dominantSumFixed

end SkolemPositivityTeaching
