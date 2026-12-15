module
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.S.ShiftedProductCoefficientBound

public section

/-!
# Apply the homogeneous radical bound to a progression product

For offsets `s ⊆ range W`, build the integer polynomial
`F(X) = ∏ t ∈ s, (X + t)`. Its roots are distinct, its degree is
`s.card`, and its coefficient bound is `W ^ s.card`. Homogenizing
at `(a,b)` gives exactly `∏ t ∈ s, (a + t*b)`. A natural pair
needs no real absolute values, and the natural product supplies the
integer evaluation's absolute value.

Source: the original project-05 archive, P.M99394,
lines 11–25 (`w061156`). The reversible reading is
`Edition/P/Consequences/R/RadicalBoundForProgressionProducts.lean`,
lines 16–30. The homogeneous radical estimate remains a hypothesis.
-/

namespace ProgressionBoundsTeaching

open ArithmeticResults Polynomial StatementData
open scoped BigOperators

/-- Apply the homogeneous estimate at a natural pair whose evaluation is
already identified as a nonzero natural number. -/
private theorem homogeneousBoundAtNaturalPair {K : ℕ → ℕ → ℕ → ℕ}
    (radicalBound : HomogeneousRadicalBound K) {f : ℤ[X]}
    (separable : (f.map (Int.castRingHom ℚ)).Separable) {H n a b value : ℕ}
    (coefficientsBounded : ∀ i, |f.coeff i| ≤ (H : ℤ)) (coprime : a.Coprime b)
    (valueNonzero : value ≠ 0)
    (evaluation : homogenizedEval2 f (a : ℤ) (b : ℤ) = (value : ℤ)) :
    max (a : ℝ) (b : ℝ) ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K f.natDegree H n : ℝ) * (abcRadical value : ℝ) := by
  have evaluationNonzero : homogenizedEval2 f (a : ℤ) (b : ℤ) ≠ 0 := by
    rw [evaluation]
    exact_mod_cast valueNonzero
  have bound := radicalBound f separable H n coefficientsBounded (a : ℤ) (b : ℤ)
    (Nat.isCoprime_iff_coprime.mpr coprime) evaluationNonzero
  simpa only [evaluation, Int.natAbs_natCast, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)] using bound

-- Project 05 · P.M99394 · lines 11–25 · w061156 · adapted
/-- The window offset bound gives a coefficient budget of `W ^ s.card`
for the polynomial encoding the progression product. -/
theorem radicalBoundForProgressionProduct {K : ℕ → ℕ → ℕ → ℕ}
    (radicalBound : HomogeneousRadicalBound K) (W n : ℕ)
    {s : Finset ℕ} (offsetsInRange : s ⊆ Finset.range W)
    {a b : ℕ} (startPositive : 0 < a) (coprime : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (abcRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
  let f : ℤ[X] := ∏ t ∈ s, (X + C (t : ℤ))
  let value : ℕ := ∏ t ∈ s, (a + t * b)
  have evaluation : homogenizedEval2 f (a : ℤ) (b : ℤ) = (value : ℤ) := by
    calc
      _ = ∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ)) := homogenization_prod_X_add_C s a b
      _ = _ := by
        dsimp only [value]
        push_cast
        rfl
  have valuePositive : 0 < value :=
    Finset.prod_pos fun t _ => startPositive.trans_le (Nat.le_add_right a (t * b))
  have degree : f.natDegree = s.card := nat_degree_prod_X_add_C s
  have bound := homogeneousBoundAtNaturalPair radicalBound (f := f) (H := W ^ s.card)
    (n := n) (a := a) (b := b) (value := value) (separable_map_prod_X_add_C s)
    (abs_coeff_prod_X_add_le_pow offsetsInRange) coprime valuePositive.ne' evaluation
  simpa only [degree, value] using bound

end ProgressionBoundsTeaching
