import P.Roth.C.ClassificationProofPlanStatements

/-!
# Why any two forms on one residue class have the same terms

Two expansions of `u (L * m + r)` may use different index sets, even different
numbers of terms. Subtracting them by index would pair unrelated bases. Instead
sum over the **union of their bases**, assigning the zero polynomial to a missing
base. Each base now occurs just once in the difference. Linear independence
forces every polynomial difference to vanish. A term with a nonzero polynomial
therefore has to occur on both sides, with the same polynomial.

The decomposition theorem gives one form with a multiplicity bound,
nondegenerate bases and conjugate pairs. Matching terms transports all three
facts to any given form. This implication assumes both independence and the
existence of that first form; neither input is proved here.

Source · project-03 · P.M15990. This teaching version keeps the definition
and six theorem types, spelling out the reindexing, agreement on the union
and three separate transfers. The reversible reading draft is
`Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean`.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M15990 · lines 9–11
open scoped Classical in
def coefficientAtBase {size : ℕ} (bases : Fin size → ℂ) (polynomials : Fin size → ℂ[X])
    (b : ℂ) : ℂ[X] :=
  ∑ i, if bases i = b then polynomials i else 0

-- Project 03 · P.M15990 · lines 13–17 · adapted
theorem coefficientAtOwnBase {size : ℕ} {bases : Fin size → ℂ}
    (polynomials : Fin size → ℂ[X]) (distinct : Function.Injective bases) (j : Fin size) :
    coefficientAtBase bases polynomials (bases j) = polynomials j := by
  have differentBases (i : Fin size) (different : i ≠ j) : bases i ≠ bases j :=
    fun equalBases => different (distinct equalBases)
  unfold coefficientAtBase
  rw [Finset.sum_eq_single j (fun i _ different => ite_eq_right (differentBases i different))
    (fun missing => (missing (Finset.mem_univ j)).elim), ite_eq_left rfl]

-- Project 03 · P.M15990 · lines 19–21 · adapted
theorem coefficientAtMissingBase {size : ℕ} {bases : Fin size → ℂ}
    (polynomials : Fin size → ℂ[X]) {b : ℂ} (missing : ¬ ∃ i, bases i = b) :
    coefficientAtBase bases polynomials b = 0 := by
  unfold coefficientAtBase
  refine Finset.sum_eq_zero ?_
  intro i _
  exact ite_eq_right (fun sameBase => missing ⟨i, sameBase⟩)

-- Project 03 · P.M15990 · lines 23–32 · adapted
theorem sumOverBases {size : ℕ} (bases : Fin size → ℂ) (polynomials : Fin size → ℂ[X])
    (support : Finset ℂ) (included : ∀ i, bases i ∈ support) (m : ℕ) :
    ∑ b ∈ support, (coefficientAtBase bases polynomials b).eval (m : ℂ) * b ^ m =
      exponentialPolynomialValue bases polynomials m := by
  classical
  -- Evaluate the grouped polynomials, then sum first over bases for each fixed i.
  unfold coefficientAtBase exponentialPolynomialValue
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  -- Exactly b = bases i contributes, even if several indices have this base.
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (included i)]

-- Project 03 · P.M15990 · lines 34–47 · adapted
theorem zeroCoefficientsOfVanishingOnFinset (independence : ExpPolyVanishingUnique)
    (support : Finset ℂ) (excludesZero : (0 : ℂ) ∉ support) (coefficient : ℂ → ℂ[X])
    (vanishes : ∀ m : ℕ, ∑ b ∈ support, (coefficient b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ support, coefficient b = 0 := by
  -- Independence takes a family indexed by Fin, so enumerate the set without repeats.
  let index : support ≃ Fin support.card := support.equivFin
  have distinct : Function.Injective (fun i => (index.symm i : ℂ)) :=
    Subtype.val_injective.comp index.symm.injective
  have nonzero (i : Fin support.card) : (index.symm i : ℂ) ≠ 0 := by
    intro isZero
    apply excludesZero
    rw [← isZero]
    exact (index.symm i).2
  have indexedSumVanishes (m : ℕ) :
      exponentialPolynomialValue (fun i => (index.symm i : ℂ))
        (fun i => coefficient (index.symm i)) m = 0 := by
    unfold exponentialPolynomialValue
    rw [Equiv.sum_comp index.symm (fun b : support => (coefficient b).eval (m : ℂ) * (b : ℂ) ^ m),
      Finset.sum_coe_sort support (fun b => (coefficient b).eval (m : ℂ) * b ^ m)]
    exact vanishes m
  have indexedCoefficientsZero :=
    independence support.card (fun i => (index.symm i : ℂ))
      (fun i => coefficient (index.symm i)) distinct nonzero indexedSumVanishes
  intro b member
  simpa using indexedCoefficientsZero (index ⟨b, member⟩)

-- Project 03 · P.M15990 · lines 49–74 · adapted
theorem existsMatchingClassTerm (independence : ExpPolyVanishingUnique)
    {u : ℕ → ℤ} {L r size otherSize : ℕ}
    {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    {otherBases : Fin otherSize → ℂ} {otherPolynomials : Fin otherSize → ℂ[X]}
    (left : ResidueClassExponentialForm u L r bases polynomials)
    (right : ResidueClassExponentialForm u L r otherBases otherPolynomials)
    (i : Fin size) : ∃ j, otherBases j = bases i ∧ otherPolynomials j = polynomials i := by
  classical
  obtain ⟨leftDistinct, leftNonzero, polynomialNonzero, leftExpansion⟩ := left
  obtain ⟨rightDistinct, rightNonzero, _, rightExpansion⟩ := right
  let allBases : Finset ℂ := Finset.univ.image bases ∪ Finset.univ.image otherBases
  have includesLeft (j : Fin size) : bases j ∈ allBases :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem bases (Finset.mem_univ j))
  have includesRight (j : Fin otherSize) : otherBases j ∈ allBases :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem otherBases (Finset.mem_univ j))
  have excludesZero : (0 : ℂ) ∉ allBases := by
    simp only [allBases, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists]
    exact ⟨leftNonzero, rightNonzero⟩

  -- Both sums evaluate to u (L * m + r), so their difference vanishes for every m.
  let difference (b : ℂ) :=
    coefficientAtBase bases polynomials b - coefficientAtBase otherBases otherPolynomials b
  have differenceVanishes (m : ℕ) :
      ∑ b ∈ allBases, (difference b).eval (m : ℂ) * b ^ m = 0 := by
    simp_rw [difference, Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib,
      sumOverBases bases polynomials allBases includesLeft,
      sumOverBases otherBases otherPolynomials allBases includesRight,
      ← leftExpansion m, ← rightExpansion m, sub_self]
  have differencesZero :=
    zeroCoefficientsOfVanishingOnFinset independence allBases excludesZero
      difference differenceVanishes
  have agreeOnUnion (b : ℂ) (member : b ∈ allBases) :
      coefficientAtBase bases polynomials b = coefficientAtBase otherBases otherPolynomials b :=
    sub_eq_zero.mp (differencesZero b member)

  -- A missing base on the right would give a zero polynomial on the left.
  have rightCoefficient :
      coefficientAtBase otherBases otherPolynomials (bases i) = polynomials i := by
    rw [← agreeOnUnion (bases i) (includesLeft i), coefficientAtOwnBase polynomials leftDistinct i]
  have occursOnRight : ∃ j, otherBases j = bases i := by
    by_contra absent
    have zero := coefficientAtMissingBase otherPolynomials absent
    exact polynomialNonzero i (rightCoefficient.symm.trans zero)
  obtain ⟨j, sameBase⟩ := occursOnRight
  refine ⟨j, sameBase, ?_⟩
  rw [← coefficientAtOwnBase otherPolynomials rightDistinct j, sameBase, rightCoefficient]

-- Project 03 · P.M15990 · lines 76–93 · adapted
theorem classFormCanonicalOfUniqueness : CanonicityFromUniqueness := by
  intro independence classDecomposition order height coefficients sequence recurrence
    residue residueInRange size bases polynomials givenForm
  obtain ⟨referenceSize, referenceBases, referencePolynomials, referenceForm,
      referenceBound, referenceNondegenerate, referenceConjugates⟩ :=
    classDecomposition order height coefficients sequence recurrence residue residueInRange
  choose sendTerm sameBase samePolynomial using
    existsMatchingClassTerm independence givenForm referenceForm
  have injective : Function.Injective sendTerm := by
    intro i j sameImage
    apply givenForm.1
    rw [← sameBase i, ← sameBase j, sameImage]

  -- For an upper bound it suffices to sum over the image of this injection.
  have multiplicityBound : ∑ i, ((polynomials i).natDegree + 1) ≤ order := by
    calc
      ∑ i, ((polynomials i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image sendTerm, ((referencePolynomials j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ equal => injective equal]
            simp_rw [samePolynomial]
      _ ≤ ∑ j, ((referencePolynomials j).natDegree + 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ order := referenceBound

  -- Distinct indices stay distinct, so no ratio acquires a positive power equal to one.
  have nondegenerate : hasNondegenerateBases bases := by
    refine ⟨givenForm.2.1, ?_⟩
    intro i j different m positive
    rw [← sameBase i, ← sameBase j]
    exact referenceNondegenerate.2 (sendTerm i) (sendTerm j)
      (fun equal => different (injective equal)) m positive

  -- Conjugation needs the reverse matching: bring the conjugate term back.
  have conjugates (i : Fin size) :
      ∃ j, bases j = starRingEnd ℂ (bases i) ∧
        polynomials j = (polynomials i).map (starRingEnd ℂ) := by
    obtain ⟨partner, conjugateBase, conjugatePolynomial⟩ := referenceConjugates (sendTerm i)
    obtain ⟨j, backBase, backPolynomial⟩ :=
      existsMatchingClassTerm independence referenceForm givenForm partner
    exact ⟨j, by rw [backBase, conjugateBase, sameBase],
      by rw [backPolynomial, conjugatePolynomial, samePolynomial]⟩
  exact ⟨multiplicityBound, nondegenerate, conjugates⟩

end SkolemPositivityTeaching
