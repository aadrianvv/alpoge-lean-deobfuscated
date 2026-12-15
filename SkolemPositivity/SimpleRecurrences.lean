import P.Roth.R.RecurrencePositivityResults
import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.R.RecurrenceRootAndDeterminantHeights
import SkolemPositivity.ClassFormUniqueness
import SkolemPositivity.CoefficientIndependence
import SkolemPositivity.ListToBoundedRecurrence

/-!
# Why simple recurrences satisfy the degree-zero promise

On the progression `n = L * m + r`, a summand `γ * z ^ n` becomes
`(γ * z ^ r) * (z ^ L) ^ m`. Distinct roots can now give the same base:
for instance, `z` and `-z` do so for even `L`. Their weights add and can
even cancel. Grouping by base addresses both possibilities. Uniqueness
then identifies each polynomial in *any* class form with a grouped constant.

The last two theorems reuse the computable tests for dominant degree zero.
They prove correctness on simple inputs, not a way to compute the roots.

Source: Levent Alpöge, Anonymous and Claude, project-03, P.M30657.
This adaptation keeps all six theorem types. It separates the vanishing
identity from coefficient uniqueness and spells out the change of exponent.
The source-facing types use `polynomialAtBase`; the proofs use the same
grouping under its teaching name `coefficientAtBase`.
The reversible reading is `Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M30657 · lines 13–21 · adapted
/-- The sum at one base is constant, including when it vanishes: `natDegree 0 = 0`. -/
theorem groupedConstantsHaveNatDegreeZero {size : ℕ} (bases weights : Fin size → ℂ) (b : ℂ) :
    (polynomialAtBase bases (fun j => C (weights j)) b).natDegree = 0 := by
  classical
  change (coefficientAtBase bases (fun j => C (weights j)) b).natDegree = 0
  have groupAsConstant :
      coefficientAtBase bases (fun j => C (weights j)) b =
        C (∑ j, if bases j = b then weights j else 0) := by
    unfold coefficientAtBase
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases sameBase : bases j = b <;> simp [sameBase]
  rw [groupAsConstant, Polynomial.natDegree_C]

-- Project 03 · P.M30657 · lines 23–44 · adapted
/-- Only the class form must have distinct bases. The other expansion may repeat a
base, so its contribution is the sum of *all* polynomials at that base. -/
theorem groupedPolynomialEqualsClassTerm {sequence : ℕ → ℤ} {stride residue size count : ℕ}
    {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    {otherBases : Fin count → ℂ} {otherPolynomials : Fin count → ℂ[X]}
    (classForm : ResidueClassExponentialForm sequence stride residue bases polynomials)
    (otherExpansion : ∀ m, (sequence (stride * m + residue) : ℂ) =
      exponentialPolynomialValue otherBases otherPolynomials m)
    (otherNonzero : ∀ j, otherBases j ≠ 0) (i : Fin size) :
    polynomialAtBase otherBases otherPolynomials (bases i) = polynomials i := by
  classical
  change coefficientAtBase otherBases otherPolynomials (bases i) = polynomials i
  obtain ⟨distinct, classNonzero, _, classExpansion⟩ := classForm
  -- Compare the two expansions on a common finite set of nonzero bases.
  let support : Finset ℂ := Finset.univ.image bases ∪ Finset.univ.image otherBases
  have containsClass (j : Fin size) : bases j ∈ support :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem bases (Finset.mem_univ j))
  have containsOther (j : Fin count) : otherBases j ∈ support :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem otherBases (Finset.mem_univ j))
  have excludesZero : (0 : ℂ) ∉ support := by
    intro zeroMem
    rcases Finset.mem_union.mp zeroMem with inClass | inOther
    · obtain ⟨j, _, atZero⟩ := Finset.mem_image.mp inClass
      exact classNonzero j atZero
    · obtain ⟨j, _, atZero⟩ := Finset.mem_image.mp inOther
      exact otherNonzero j atZero

  -- Subtract in the order "other minus class". Both sums give the same term of
  -- the sequence, so their difference vanishes at every natural number.
  let difference (b : ℂ) : ℂ[X] :=
    coefficientAtBase otherBases otherPolynomials b - coefficientAtBase bases polynomials b
  have vanishes (m : ℕ) : ∑ b ∈ support, (difference b).eval (m : ℂ) * b ^ m = 0 := by
    unfold difference
    simp_rw [Polynomial.eval_sub, sub_mul]
    rw [Finset.sum_sub_distrib,
      sumOverBases otherBases otherPolynomials support containsOther,
      sumOverBases bases polynomials support containsClass,
      ← otherExpansion m, ← classExpansion m, sub_self]
  have equalAtBase : difference (bases i) = 0 :=
    zeroCoefficientsOfVanishingOnFinset complexExponentialPolynomialsIndependent support excludesZero
      difference vanishes (bases i) (containsClass i)
  calc
    coefficientAtBase otherBases otherPolynomials (bases i) =
        coefficientAtBase bases polynomials (bases i) := sub_eq_zero.mp equalAtBase
    _ = polynomials i := coefficientAtOwnBase polynomials distinct i

-- Project 03 · P.M30657 · lines 46–64 · adapted
/-- Every polynomial in a class form of a simple recurrence is constant.
Neither a special choice of stride nor a bound on the residue is needed. -/
theorem simpleClassTermHasNatDegreeZero {order height : ℕ}
    {coefficients : Fin order → ℤ} {sequence : ℕ → ℤ}
    (simple : IsSimpleRecurrence2 order height coefficients sequence)
    {stride residue size : ℕ} {bases : Fin size → ℂ} {polynomials : Fin size → ℂ[X]}
    (classForm : ResidueClassExponentialForm sequence stride residue bases polynomials)
    (i : Fin size) : (polynomials i).natDegree = 0 := by
  -- We need the power-sum identity and nonvanishing, not the height estimates.
  obtain ⟨K, _, _, σ, _, roots, amplitudes, _, _, _, rootsNonzero, _, _, _, _, powerSumFormula⟩ :=
    simple_recurrence_height_bounds order height coefficients sequence simple
  let strideBase (j : Fin order) : ℂ := σ (roots j) ^ stride
  let weight (j : Fin order) : ℂ := σ (amplitudes j) * σ (roots j) ^ residue
  have strideBaseNonzero (j : Fin order) : strideBase j ≠ 0 :=
    pow_ne_zero stride ((_root_.map_ne_zero σ).mpr (rootsNonzero j))
  have restrictedExpansion (m : ℕ) :
      (sequence (stride * m + residue) : ℂ) =
        exponentialPolynomialValue strideBase (fun j => C (weight j)) m := by
    -- Embed the identity from K into ℂ, then split the exponent summand by summand.
    have embedded : σ (sequence (stride * m + residue) : K) =
        σ (∑ j, amplitudes j * roots j ^ (stride * m + residue)) :=
      congrArg σ (powerSumFormula (stride * m + residue))
    rw [_root_.map_intCast, _root_.map_sum] at embedded
    unfold exponentialPolynomialValue
    refine embedded.trans (Finset.sum_congr rfl ?_)
    intro j _
    unfold weight strideBase
    rw [Polynomial.eval_C, _root_.map_mul, _root_.map_pow,
      add_comm (stride * m) residue, pow_add, pow_mul, mul_assoc]
  rw [← groupedPolynomialEqualsClassTerm classForm restrictedExpansion strideBaseNonzero i]
  exact groupedConstantsHaveNatDegreeZero strideBase weight (bases i)

-- Project 03 · P.M30657 · lines 66–78 · adapted
/-- A simple input provides both hypotheses shared by the two degree-zero tests. -/
theorem simpleInputGivesDegreeZeroPromise :
    ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
      ValidRecurrenceListInput coefficients initial ∧
      AllNonemptyClassesSatisfy (fun _ bases polynomials =>
        maximalDominantDegree bases polynomials = 0) coefficients.length
        (forwardListRecurrenceTerm coefficients initial) := by
  intro coefficients initial simple
  obtain ⟨sameLength, separable, constantNonzero⟩ := simple
  have valid : ValidRecurrenceListInput coefficients initial := ⟨sameLength, constantNonzero⟩
  obtain ⟨recurrence, nonzero, coefficientsBounded, initialBounded⟩ :=
    boundedRecurrenceFromValidLists coefficients initial valid
  have simpleRecurrence : IsSimpleRecurrence2 coefficients.length
      (recurrenceInputMaxAbs coefficients initial) (fun i => coefficients.get i)
      (forwardListRecurrenceTerm coefficients initial) :=
    ⟨recurrence, separable, nonzero, coefficientsBounded, initialBounded⟩
  refine ⟨valid, ?_⟩
  intro residue _ size bases polynomials classForm _
  -- Every degree is zero, so the supremum over just the dominant terms is zero.
  unfold maximalDominantDegree
  apply Nat.le_zero.mp
  refine Finset.sup_le ?_
  intro i _
  exact (simpleClassTermHasNatDegreeZero simpleRecurrence classForm i).le

-- Project 03 · P.M30657 · lines 80–85 · adapted
/-- The global test includes the initial terms. -/
theorem globalNonnegativityOnSimpleInputs :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ m, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨test, computableTest, correct⟩ := simpleDominantPositivityProof.1
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZero⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZero

-- Project 03 · P.M30657 · lines 87–92 · adapted
/-- The eventual test allows finitely many negative terms. -/
theorem eventualNonnegativityOnSimpleInputs :
    ∃ test : List ℤ × List ℤ → Bool, Computable test ∧
      ∀ coefficients initial : List ℤ, SimpleRecurrenceListInput coefficients initial →
        (test (coefficients, initial) = true ↔
          ∀ᶠ m in Filter.atTop, 0 ≤ forwardListRecurrenceTerm coefficients initial m) := by
  obtain ⟨test, computableTest, correct⟩ := simpleDominantPositivityProof.2
  refine ⟨test, computableTest, ?_⟩
  intro coefficients initial simple
  obtain ⟨valid, degreeZero⟩ := simpleInputGivesDegreeZeroPromise coefficients initial simple
  exact correct coefficients initial valid degreeZero

end SkolemPositivityTeaching
