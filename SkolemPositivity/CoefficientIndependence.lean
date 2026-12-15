import P.Roth.S.SkolemProblemSpecifications
import P.Roth.C.ClassificationProofPlanStatements

/-!
# A finite test for vanishing exponential polynomials

Write `v(k) = ∑ᵢ Pᵢ(k) bᵢ ^ k`. Instead of taking a confluent Vandermonde
determinant, the archive applies the shift operator minus a scalar:
`v(k + 1) - a * v(k)`. For the term at base `b`, the new coefficient is
`b * P(X + 1) - a * P(X)`. At `b = a) this lowers positive degree and
annihilates a constant. At a different base, it multiplies the old leading
coefficient by `b - a`, so it cannot annihilate a nonzero polynomial.

One application consumes one initial zero but also saves at least one unit of
the budget `∑ᵢ (natDegree Pᵢ + 1)`. If the last coefficient is constant,
drop its vanished term and use the original value at zero to recover it. If
it has positive degree, induction makes its weighted difference vanish,
which would force a nonconstant polynomial to be invariant under translation
by one. This is impossible in characteristic zero.

Sources · project-03 · P.M43828 and P.M97048. The teaching version retains the
original types, with the induction reorganized around the saved unit of the
budget. The reversible drafts are
`Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean` and
`Edition/P/Roth/E/ExponentialSumCoefficientUniqueness.lean`. The two
uniqueness predicates and the evaluation of a sum are imported definitions,
not imported uniqueness proofs.
-/

noncomputable section

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

variable {F : Type} [Field F]

-- Project 03 · P.M43828 · lines 11–12
private def weightedDifference (base chosenBase : F) (polynomial : F[X]) : F[X] :=
  C base * polynomial.comp (X + C 1) - C chosenBase * polynomial

-- Project 03 · P.M43828 · lines 14–23 · adapted
private theorem valueOfWeightedDifference {size : ℕ} (bases : Fin size → F)
    (polynomials : Fin size → F[X]) (chosenBase : F) (k : ℕ) :
    exponentialPolynomialValue bases
        (fun i => weightedDifference (bases i) chosenBase (polynomials i)) k =
      exponentialPolynomialValue bases polynomials (k + 1) -
        chosenBase * exponentialPolynomialValue bases polynomials k := by
  unfold exponentialPolynomialValue
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- Expanding k+1 shifts the argument of P and contributes one copy of the base.
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [weightedDifference, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

-- Project 03 · P.M43828 · lines 25–30 · adapted
private theorem weightedDifferenceDegreeLe (base chosenBase : F) (polynomial : F[X]) :
    (weightedDifference base chosenBase polynomial).natDegree ≤ polynomial.natDegree := by
  have shiftedDegree : (polynomial.comp (X + C 1)).natDegree = polynomial.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have weightedShiftDegree :
      (C base * polynomial.comp (X + C 1)).natDegree ≤ polynomial.natDegree :=
    (natDegree_C_mul_le _ _).trans shiftedDegree.le
  have weightedOriginalDegree : (C chosenBase * polynomial).natDegree ≤ polynomial.natDegree :=
    natDegree_C_mul_le _ _
  unfold weightedDifference
  exact (natDegree_sub_le _ _).trans (max_le weightedShiftDegree weightedOriginalDegree)

-- Project 03 · P.M43828 · lines 32–37 · adapted
private theorem coefficientOfShiftAtOriginalDegree (polynomial : F[X]) :
    (polynomial.comp (X + C 1)).coeff polynomial.natDegree = polynomial.leadingCoeff := by
  have shiftedDegree : (polynomial.comp (X + C 1)).natDegree = polynomial.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have shiftHasPositiveDegree : (X + C (1 : F)).natDegree ≠ 0 := by
    rw [natDegree_X_add_C]
    exact one_ne_zero
  rw [← shiftedDegree, coeff_natDegree, leadingCoeff_comp shiftHasPositiveDegree,
    leadingCoeff_X_add_C, one_pow, mul_one]

-- Project 03 · P.M43828 · lines 39–47 · adapted
private theorem coefficientZeroOfDifferentBaseDifferenceZero {base chosenBase : F}
    (differentBases : base ≠ chosenBase) {polynomial : F[X]}
    (differenceZero : weightedDifference base chosenBase polynomial = 0) : polynomial = 0 := by
  have topCoefficientZero :=
    congrArg (fun q => q.coeff polynomial.natDegree) differenceZero
  simp only [weightedDifference, coeff_sub, coeff_C_mul, coefficientOfShiftAtOriginalDegree,
    coeff_natDegree, coeff_zero] at topCoefficientZero
  have factoredTopCoefficientZero : (base - chosenBase) * polynomial.leadingCoeff = 0 := by
    rw [sub_mul]
    exact topCoefficientZero
  rcases mul_eq_zero.mp factoredTopCoefficientZero with sameBase | leadingCoefficientZero
  · exact (differentBases (sub_eq_zero.mp sameBase)).elim
  · exact leadingCoeff_eq_zero.mp leadingCoefficientZero

-- Project 03 · P.M43828 · lines 49–52 · adapted
private theorem ownBaseDifferenceOfConstant (chosenBase : F) {polynomial : F[X]}
    (constant : polynomial.natDegree = 0) :
    weightedDifference chosenBase chosenBase polynomial = 0 := by
  rw [eq_C_of_natDegree_eq_zero constant]
  simp [weightedDifference]

-- Project 03 · P.M43828 · lines 54–76 · adapted
private theorem ownBaseDifferenceLowersDegree (chosenBase : F) {polynomial : F[X]}
    (positiveDegree : 0 < polynomial.natDegree) :
    (weightedDifference chosenBase chosenBase polynomial).natDegree < polynomial.natDegree := by
  have shiftedDegree : (polynomial.comp (X + C 1)).natDegree = polynomial.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have shiftedNonzero : polynomial.comp (X + C 1) ≠ 0 := by
    intro shiftedZero
    rw [shiftedZero, natDegree_zero] at shiftedDegree
    omega
  -- Translation preserves the leading term, which cancels on subtraction.
  have unscaledDegreeDrops :
      (polynomial.comp (X + C 1) - polynomial).natDegree < polynomial.natDegree := by
    by_cases cancels : polynomial.comp (X + C 1) - polynomial = 0
    · rw [cancels, natDegree_zero]
      exact positiveDegree
    · refine natDegree_lt_natDegree cancels ?_
      have equalDegrees : (polynomial.comp (X + C 1)).degree = polynomial.degree := by
        rw [degree_eq_natDegree shiftedNonzero, degree_eq_natDegree (ne_zero_of_natDegree_gt
          positiveDegree), shiftedDegree]
      have equalLeadingCoefficients :
          (polynomial.comp (X + C 1)).leadingCoeff = polynomial.leadingCoeff := by
        rw [leadingCoeff, shiftedDegree, coefficientOfShiftAtOriginalDegree]
      calc
        (polynomial.comp (X + C 1) - polynomial).degree <
            (polynomial.comp (X + C 1)).degree :=
          degree_sub_lt_left equalDegrees shiftedNonzero equalLeadingCoefficients
        _ = polynomial.degree := equalDegrees
  calc
    (weightedDifference chosenBase chosenBase polynomial).natDegree
        = (C chosenBase * (polynomial.comp (X + C 1) - polynomial)).natDegree := by
          rw [weightedDifference, mul_sub]
    _ ≤ (polynomial.comp (X + C 1) - polynomial).natDegree := natDegree_C_mul_le _ _
    _ < polynomial.natDegree := unscaledDegreeDrops

-- Project 03 · P.M43828 · lines 78–93 · adapted
private theorem degreeZeroOfShiftInvariant [CharZero F] {polynomial : F[X]}
    (shiftInvariant : polynomial.comp (X + C 1) = polynomial) :
    polynomial.natDegree = 0 := by
  have valueAtNatural (k : ℕ) : polynomial.eval (k : F) = polynomial.eval 0 := by
    induction k with
    | zero => simp
    | succ k previousValue =>
      have sameValue := congrArg (eval (k : F)) shiftInvariant
      simp only [eval_comp, eval_add, eval_X, eval_C] at sameValue
      rw [Nat.cast_succ, sameValue, previousValue]
  have infinitelyManyNaturals : (Set.range fun k : ℕ => (k : F)).Infinite :=
    Set.infinite_range_of_injective (Nat.cast_injective (R := F))
  have equalsConstant : polynomial - C (polynomial.eval 0) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine infinitelyManyNaturals.mono ?_
    rintro _ ⟨k, rfl⟩
    simp [valueAtNatural k]
  rw [sub_eq_zero.mp equalsConstant, natDegree_C]

-- Project 03 · P.M43828 · lines 95–163 · adapted
private theorem initialVanishingByInduction [CharZero F] (N : ℕ) :
    ∀ (size : ℕ) (bases : Fin size → F) (polynomials : Fin size → F[X]),
      Function.Injective bases → (∀ i, bases i ≠ 0) →
      ∑ i, ((polynomials i).natDegree + 1) ≤ N →
      (∀ k < N, exponentialPolynomialValue bases polynomials k = 0) →
      ∀ i, polynomials i = 0 := by
  induction N with
  | zero =>
    intro size bases polynomials _ _ budget _ i
    have oneTermLeBudget := Finset.single_le_sum (f := fun i => (polynomials i).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  | succ N inductionHypothesis =>
    intro size bases polynomials distinct nonzero budget initialZeros
    rcases size with _ | previousSize
    · exact fun i => i.elim0
    let chosenBase := bases (Fin.last previousSize)
    let differences : Fin (previousSize + 1) → F[X] :=
      fun i => weightedDifference (bases i) chosenBase (polynomials i)
    have oneFewerInitialZero (k : ℕ) (below : k < N) :
        exponentialPolynomialValue bases differences k = 0 := by
      unfold differences
      rw [valueOfWeightedDifference, initialZeros (k + 1) (by omega),
        initialZeros k (by omega), mul_zero, sub_zero]
    have recoverEarlierCoefficient (i : Fin previousSize)
        (zeroDifference : differences (Fin.castSucc i) = 0) :
        polynomials (Fin.castSucc i) = 0 := by
      have differentFromLast : bases (Fin.castSucc i) ≠ chosenBase :=
        fun equalBases => (Fin.castSucc_lt_last i).ne (distinct equalBases)
      exact coefficientZeroOfDifferentBaseDifferenceZero differentFromLast zeroDifference
    rw [Fin.sum_univ_castSucc] at budget
    have earlierBudgetDoesNotIncrease :
        ∑ i : Fin previousSize, ((differences (Fin.castSucc i)).natDegree + 1) ≤
          ∑ i : Fin previousSize, ((polynomials (Fin.castSucc i)).natDegree + 1) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact Nat.add_le_add_right (weightedDifferenceDegreeLe (bases (Fin.castSucc i))
        chosenBase (polynomials (Fin.castSucc i))) 1

    by_cases constantLast : (polynomials (Fin.last previousSize)).natDegree = 0
    · -- The last term disappears, so omit its degree-plus-one from the new budget.
      have lastDifferenceZero : differences (Fin.last previousSize) = 0 :=
        ownBaseDifferenceOfConstant chosenBase constantLast
      have smallerBudget :
          ∑ i : Fin previousSize, ((differences (Fin.castSucc i)).natDegree + 1) ≤ N := by
        omega
      have shortenedSumVanishes (k : ℕ) (below : k < N) :
          exponentialPolynomialValue (bases ∘ Fin.castSucc) (differences ∘ Fin.castSucc) k = 0 := by
        rw [← oneFewerInitialZero k below]
        simp only [exponentialPolynomialValue, Function.comp_apply]
        rw [Fin.sum_univ_castSucc (n := previousSize), lastDifferenceZero,
          eval_zero, zero_mul, add_zero]
      have earlierDifferencesZero :=
        inductionHypothesis previousSize (bases ∘ Fin.castSucc) (differences ∘ Fin.castSucc)
          (distinct.comp (Fin.castSucc_injective previousSize)) (fun i => nonzero _) smallerBudget
          shortenedSumVanishes
      have earlierPolynomialsZero (i : Fin previousSize) : polynomials (Fin.castSucc i) = 0 :=
        recoverEarlierCoefficient i (earlierDifferencesZero i)
      -- Return to the original sum at k=0, where only the constant term can remain.
      have lastValueAtZero : (polynomials (Fin.last previousSize)).eval 0 = 0 := by
        have originalValueAtZero := initialZeros 0 (Nat.succ_pos N)
        simpa only [exponentialPolynomialValue, Fin.sum_univ_castSucc (n := previousSize),
          earlierPolynomialsZero, eval_zero, Finset.sum_const_zero, zero_add, pow_zero,
          mul_one, Nat.cast_zero] using originalValueAtZero
      have lastPolynomialZero : polynomials (Fin.last previousSize) = 0 := by
        rw [eq_C_of_natDegree_eq_zero constantLast, coeff_zero_eq_eval_zero, lastValueAtZero, map_zero]
      intro i
      induction i using Fin.lastCases with
      | last => exact lastPolynomialZero
      | cast i => exact earlierPolynomialsZero i
    · -- A strict degree drop saves a unit without needing to remove any index.
      have lastDegreeDrops : (differences (Fin.last previousSize)).natDegree <
          (polynomials (Fin.last previousSize)).natDegree :=
        ownBaseDifferenceLowersDegree chosenBase (Nat.pos_of_ne_zero constantLast)
      have smallerBudget : ∑ i, ((differences i).natDegree + 1) ≤ N := by
        rw [Fin.sum_univ_castSucc]
        omega
      have lastDifferenceZero := inductionHypothesis (previousSize + 1) bases differences
        distinct nonzero smallerBudget oneFewerInitialZero (Fin.last previousSize)
      have factoredDifferenceZero :
          C chosenBase * ((polynomials (Fin.last previousSize)).comp (X + C 1) -
            polynomials (Fin.last previousSize)) = 0 := by
        rw [mul_sub]
        exact lastDifferenceZero
      have chosenBaseNonzero : C chosenBase ≠ 0 :=
        fun zero => nonzero (Fin.last previousSize) (C_eq_zero.mp zero)
      have shiftInvariant : (polynomials (Fin.last previousSize)).comp (X + C 1) =
          polynomials (Fin.last previousSize) :=
        sub_eq_zero.mp ((mul_eq_zero.mp factoredDifferenceZero).resolve_left chosenBaseNonzero)
      exact (constantLast (degreeZeroOfShiftInvariant shiftInvariant)).elim

-- Project 03 · P.M43828 · lines 165–167 · adapted
theorem initialZerosForceAllCoefficientsZero : ExpPolySumUniquenessSpec := by
  intro field _ _ N size bases polynomials distinct nonzero budget initialZeros
  exact initialVanishingByInduction N size bases polynomials distinct nonzero budget initialZeros

-- Project 03 · P.M97048 · lines 10–13 · adapted
theorem complexExponentialPolynomialsIndependent : ExpPolyVanishingUnique := by
  intro size bases polynomials distinct nonzero vanishesEverywhere
  let multiplicity := ∑ i, ((polynomials i).natDegree + 1)
  have vanishesInitially (k : ℕ) (_ : k < multiplicity) :
      exponentialPolynomialValue bases polynomials k = 0 :=
    vanishesEverywhere k
  exact initialZerosForceAllCoefficientsZero ℂ multiplicity size bases polynomials distinct nonzero
    le_rfl vanishesInitially

end SkolemPositivityTeaching
