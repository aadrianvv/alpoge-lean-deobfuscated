import Notes.SkolemClassIndexCutoff.StatementData
import Mathlib.Tactic.NormNum

/-!
# An integral tuple of house at most B has form height at most log B

The leading one in the form-height tuple fixes every finite-place
maximum at one: all original entries are algebraic integers. At each
infinite place the same leading coordinate supplies a lower bound of
one, while the conjugate coefficient bound gives an upper bound B.

The infinite-place multiplicities sum to the field degree. Thus the
relative height is positive and at most B raised to that degree.
The logarithm converts the power into a factor, which cancels in
the normalized height.

Source: [project-03 P.M55551, lines 10–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L10-L68).
-/

noncomputable section

namespace SkolemZeroTeaching

open SkolemClassIndexCutoffData
open CubicDiscriminantTeaching
open NumberField

/-- An algebraic integer has norm at most one at each finite place. -/
theorem finitePlaceLeOneOfIntegral {K : Type} [Field K] [NumberField K]
    (place : FinitePlace K) {x : K} (integral : IsIntegral ℤ x) : place x ≤ 1 := by
  let integer : 𝓞 K := ⟨x, integral⟩
  have integerBound : place (integer : K) ≤ 1 := by
    rw [← FinitePlace.mk_maximalIdeal place, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one K _ integer
  exact integerBound

private theorem paddedSupremumBetween {K : Type*} [One K] {count : ℕ}
    (entries : Fin count → K) (value : K → ℝ) (valueAtOne : value 1 = 1)
    {bound : ℝ} (oneLeBound : 1 ≤ bound) (entryBound : ∀ i, value (entries i) ≤ bound) :
    (1 ≤ ⨆ j : Fin (count + 1), value ((Fin.cons 1 entries : Fin (count + 1) → K) j)) ∧
      (⨆ j : Fin (count + 1), value ((Fin.cons 1 entries : Fin (count + 1) → K) j)) ≤ bound := by
  let values : Fin (count + 1) → ℝ := fun i => value ((Fin.cons 1 entries : Fin (count + 1) → K) i)
  change 1 ≤ (⨆ i, values i) ∧ (⨆ i, values i) ≤ bound
  constructor
  · have leadingValue : values 0 = 1 := by simp [values, valueAtOne]
    calc
      1 = values 0 := leadingValue.symm
      _ ≤ ⨆ i, values i := le_ciSup (Finite.bddAbove_range values) 0
  · refine ciSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [values, Fin.cons_zero, valueAtOne] using oneLeBound
    · simpa only [values, Fin.cons_succ] using entryBound j

/-- Turn the finite and infinite local bounds into an upper bound for the normalized height. -/
theorem formHeightLeLogOfPlaceBounds {K : Type} [Field K] [NumberField K] {count : ℕ}
    (entries : Fin count → K) (finiteBound : ∀ (place : FinitePlace K) i, place (entries i) ≤ 1)
    {bound : ℝ} (oneLeBound : 1 ≤ bound)
    (infiniteBound : ∀ (place : InfinitePlace K) i, place (entries i) ≤ bound) :
    generatorAbsoluteLogHeight entries ≤ Real.log bound := by
  classical
  let padded : Fin (count + 1) → K := Fin.cons 1 entries
  have finiteFactors (place : FinitePlace K) : finiteTupleNorm place padded = 1 := by
    have localInterval := paddedSupremumBetween entries (fun x => place x) (by simp)
      (le_rfl : (1 : ℝ) ≤ 1) (finiteBound place)
    exact le_antisymm localInterval.2 localInterval.1
  have infiniteFactors (place : InfinitePlace K) :
      1 ≤ infiniteTupleNorm place padded ∧ infiniteTupleNorm place padded ≤ bound :=
    paddedSupremumBetween entries (fun x => place x) (by simp) oneLeBound (infiniteBound place)
  have finiteProductIsOne : (∏ᶠ place : FinitePlace K, finiteTupleNorm place padded) = 1 := by
    simp only [finiteFactors, finprod_one]
  have heightProduct :
      relativeTupleMultiplicativeHeight padded =
        ∏ place : InfinitePlace K, infiniteTupleNorm place padded ^ place.mult := by
    unfold relativeTupleMultiplicativeHeight
    rw [finiteProductIsOne, mul_one]
  have infiniteFactorPositive (place : InfinitePlace K) :
      0 < infiniteTupleNorm place padded ^ place.mult :=
    pow_pos (zero_lt_one.trans_le (infiniteFactors place).1) _
  have relativePositive : 0 < relativeTupleMultiplicativeHeight padded := by
    rw [heightProduct]
    exact Finset.prod_pos fun place _ => infiniteFactorPositive place
  have relativeUpper : relativeTupleMultiplicativeHeight padded ≤ bound ^ Module.finrank ℚ K := by
    rw [heightProduct]
    calc
      _ ≤ ∏ place : InfinitePlace K, bound ^ place.mult :=
        Finset.prod_le_prod₀ (fun place _ => (infiniteFactorPositive place).le)
          (fun place _ => pow_le_pow_left₀ (zero_le_one.trans (infiniteFactors place).1)
            (infiniteFactors place).2 _)
      _ = bound ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have fieldDegreePositive : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  change Real.log (relativeTupleMultiplicativeHeight padded) / (Module.finrank ℚ K : ℝ) ≤ Real.log bound
  rw [div_le_iff₀ fieldDegreePositive]
  calc
    Real.log (relativeTupleMultiplicativeHeight padded) ≤ Real.log (bound ^ Module.finrank ℚ K) :=
      Real.log_le_log relativePositive relativeUpper
    _ = (Module.finrank ℚ K : ℝ) * Real.log bound := Real.log_pow _ _
    _ = Real.log bound * (Module.finrank ℚ K : ℝ) := mul_comm _ _

/-- The integral-house hypothesis supplies all the required local estimates. -/
theorem formHeightLeLogOfIntegralHouseBound : FormHeightLeLogHouseSpec := by
  intro K _ _ count bound entries oneLeBound entryProperties
  refine formHeightLeLogOfPlaceBounds entries (fun place i => finitePlaceLeOneOfIntegral place
    (entryProperties i).1) oneLeBound ?_
  intro place i
  rw [← place.norm_embedding_eq]
  exact (entryProperties i).2 place.embedding

end SkolemZeroTeaching
