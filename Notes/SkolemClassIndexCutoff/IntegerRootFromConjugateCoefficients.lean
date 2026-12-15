import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# An integer root cannot exceed the coefficient bound plus one

Choose an embedding in which the nonzero integral leading coefficient
has norm at least one. All coefficients are bounded in this embedding,
so the ratio in the Cauchy bound is at most the prescribed coefficient
bound. An integer root maps to the same integer in the complex field.

This is the zero-set branch where all surviving coefficient polynomials
evaluate to zero at the same index. It does not use a nonzero-evaluation
estimate for a vanishing exponential sum.

Source: [project-03 P.M97121, lines 10–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97121.lean#L10-L49).
-/

noncomputable section

namespace SkolemZeroTeaching

open NumberField Polynomial

/-- A nonzero algebraic integer cannot be small at every infinite place. -/
theorem existsConjugateNormAtLeastOne {K : Type} [Field K] [NumberField K] {x : K}
    (integral : IsIntegral ℤ x) (nonzero : x ≠ 0) :
    ∃ embedding : K →+* ℂ, 1 ≤ ‖embedding x‖ := by
  let integer : 𝓞 K := ⟨x, integral⟩
  have integerNonzero : integer ≠ 0 := by
    intro isZero
    exact nonzero (congrArg (fun a : 𝓞 K => (a : K)) isZero)
  obtain ⟨distinguished⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_contra noLargeConjugate
  have everyPlaceSmall (place : InfinitePlace K) : place integer < 1 := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact lt_of_not_ge fun notSmall => noLargeConjugate ⟨place.embedding, notSmall⟩
  -- Integral norms force the distinguished place to be large when all others are small.
  have distinguishedLarge : 1 ≤ distinguished integer :=
    InfinitePlace.one_le_of_lt_one integerNonzero (fun {place} _ => everyPlaceSmall place)
  exact (not_lt_of_ge distinguishedLarge) (everyPlaceSmall distinguished)

private theorem cauchyBoundLeOfLargeLeadingCoeff {p : ℂ[X]} {bound : ℝ}
    (boundNonnegative : 0 ≤ bound) (coefficientsBounded : ∀ j, ‖p.coeff j‖ ≤ bound)
    (leadingNormAtLeastOne : 1 ≤ ‖p.leadingCoeff‖) : (cauchyBound p : ℝ) ≤ bound + 1 := by
  let largestLowerCoefficient := (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊)
  have supremumBound : largestLowerCoefficient ≤ bound.toNNReal := by
    refine Finset.sup_le fun j _ => NNReal.coe_le_coe.mp ?_
    simpa only [coe_nnnorm, Real.coe_toNNReal _ boundNonnegative] using coefficientsBounded j
  have realSupremumBound : (largestLowerCoefficient : ℝ) ≤ bound := by
    calc
      (largestLowerCoefficient : ℝ) ≤ (bound.toNNReal : ℝ) := NNReal.coe_le_coe.mpr supremumBound
      _ = bound := Real.coe_toNNReal _ boundNonnegative
  have ratioBound : (largestLowerCoefficient : ℝ) / ‖p.leadingCoeff‖ ≤ bound :=
    (div_le_self (NNReal.coe_nonneg _) leadingNormAtLeastOne).trans realSupremumBound
  change ((largestLowerCoefficient / ‖p.leadingCoeff‖₊ + 1 : NNReal) : ℝ) ≤ bound + 1
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm]
  exact add_le_add ratioBound le_rfl

/-- The exact integer-root cutoff, with the original coefficient hypotheses expanded. -/
theorem integerRootAbsLeOfConjugateCoefficientBound :
    ∀ (K : Type) [Field K] [NumberField K] (bound : ℝ) (polynomial : K[X]),
      polynomial ≠ 0 → 1 ≤ bound →
      (∀ j, IsIntegral ℤ (polynomial.coeff j) ∧
        ∀ embedding : K →+* ℂ, ‖embedding (polynomial.coeff j)‖ ≤ bound) →
      ∀ index : ℤ, polynomial.eval (index : K) = 0 → |(index : ℝ)| ≤ bound + 1 := by
  intro K _ _ bound polynomial nonzero boundAtLeastOne coefficients index root
  have leadingIntegral : IsIntegral ℤ polynomial.leadingCoeff :=
    (coefficients polynomial.natDegree).1
  have leadingNonzero : polynomial.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr nonzero
  obtain ⟨embedding, leadingLarge⟩ := existsConjugateNormAtLeastOne leadingIntegral leadingNonzero
  let complexPolynomial : ℂ[X] := polynomial.map embedding
  have complexNonzero : complexPolynomial ≠ 0 :=
    (Polynomial.map_ne_zero_iff embedding.injective).mpr nonzero
  have complexRoot : complexPolynomial.IsRoot (index : ℂ) := by
    have sameInteger : (index : ℂ) = embedding (index : K) := by simp
    rw [IsRoot.def, sameInteger, show complexPolynomial = polynomial.map embedding from rfl,
      eval_map_apply, root, map_zero]
  have complexCoefficientsBounded (j : ℕ) : ‖complexPolynomial.coeff j‖ ≤ bound := by
    change ‖(polynomial.map embedding).coeff j‖ ≤ bound
    rw [coeff_map]
    exact (coefficients j).2 embedding
  have complexLeadingLarge : 1 ≤ ‖complexPolynomial.leadingCoeff‖ := by
    change 1 ≤ ‖(polynomial.map embedding).leadingCoeff‖
    rw [leadingCoeff_map]
    exact leadingLarge
  have cauchyCutoff : (cauchyBound complexPolynomial : ℝ) ≤ bound + 1 :=
    cauchyBoundLeOfLargeLeadingCoeff (zero_le_one.trans boundAtLeastOne)
      complexCoefficientsBounded complexLeadingLarge
  have normLessThanCauchy : ‖(index : ℂ)‖ < (cauchyBound complexPolynomial : ℝ) := by
    rw [← coe_nnnorm]
    exact NNReal.coe_lt_coe.mpr (complexRoot.norm_lt_cauchyBound complexNonzero)
  rw [Complex.norm_intCast] at normLessThanCauchy
  exact normLessThanCauchy.le.trans cauchyCutoff

end SkolemZeroTeaching
