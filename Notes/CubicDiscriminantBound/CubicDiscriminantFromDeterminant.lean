import Notes.CubicDiscriminantBound.StatementData
import Notes.CubicDiscriminantBound.ScaledGeneratorEmbeddingBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From a determinant bound to the cubic logarithmic bound

Source: [project-03 P.M36681:449](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L449)
and [455–494](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L455-L494).

Write d = m + 1 and H for relative multiplicative height. Logarithms
turn the squared determinant estimate into a factorial term plus
d * m * log H. Bound log (d!) by d * m, factor out the result, and
use 1 + log H ≤ d * (1 + log H / d). The generator-height definition
converts this into the original coefficient 2*d^3. Constructing the
basis and establishing the determinant estimate are separate inputs.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

/-- The factorial term is bounded using d! ≤ d^d and log d ≤ d − 1. -/
theorem logSuccessorFactorialLeSuccessorMul (m : ℕ) :
    Real.log ((m + 1).factorial : ℝ) ≤ (m + 1 : ℝ) * m := by
  have successorPos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos m
  have factorialPos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have factorialBound : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
    exact_mod_cast Nat.factorial_le_pow (m + 1)
  have logSuccessorLeM : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    calc
      _ ≤ ((m + 1 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos successorPos
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  calc
    _ ≤ Real.log (((m + 1 : ℕ) : ℝ) ^ (m + 1)) := Real.log_le_log factorialPos factorialBound
    _ = ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pow _ _
    _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using
      mul_le_mul_of_nonneg_left logSuccessorLeM successorPos.le

variable {F : Type} [Field F] [NumberField F]

theorem generatorAbsoluteLogHeightOfRelative {n m : ℕ} (α : Fin n → F) (H : ℝ)
    (degree : Module.finrank ℚ F = m + 1)
    (heightDef : H = relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F)) :
    generatorAbsoluteLogHeight α = Real.log H / (m + 1 : ℝ) := by
  rw [generatorAbsoluteLogHeight, degree, ← heightDef, Nat.cast_add, Nat.cast_one]

/-- The determinant square becomes two additive logarithmic terms. -/
theorem logDiscriminantAbsLeFactorialAndHeight {m : ℕ} (H : ℝ) (heightGeOne : 1 ≤ H)
    (determinantBound : |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) :
    Real.log |(discr F : ℝ)| ≤
      2 * (Real.log ((m + 1).factorial : ℝ) + ((m + 1 : ℝ) * m) * Real.log H) := by
  have discrPos : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have heightPos : 0 < H := zero_lt_one.trans_le heightGeOne
  have factorialPos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  calc
    _ ≤ Real.log ((((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) :=
      Real.log_le_log discrPos determinantBound
    _ = _ := by
      rw [Real.log_pow, Real.log_mul factorialPos.ne' (pow_pos (pow_pos heightPos _) _).ne',
        Real.log_pow, Real.log_pow]
      push_cast
      ring

/-- Factor the upper bound as 2*d*(d−1)*(1 + log H). Replacing d−1 by d
costs at most d² before the remaining factor is absorbed by normalization. -/
private theorem factorialAndHeightLeCubicBudget (m : ℕ) {H : ℝ} (heightGeOne : 1 ≤ H) :
    2 * (Real.log ((m + 1).factorial : ℝ) + ((m + 1 : ℝ) * m) * Real.log H) ≤
      2 * (m + 1 : ℝ) ^ 3 * (1 + Real.log H / (m + 1 : ℝ)) := by
  let d : ℝ := (m + 1 : ℝ)
  have oneLeD : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have dPos : 0 < d := zero_lt_one.trans_le oneLeD
  have mLeD : (m : ℝ) ≤ d := le_add_of_nonneg_right zero_le_one
  have logNonneg : 0 ≤ Real.log H := Real.log_nonneg heightGeOne
  have coefficientLeSquare : d * m ≤ d ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left mLeD dPos.le
  have normalizedAbsorbs : 1 + Real.log H ≤ d * (1 + Real.log H / d) := by
    calc
      _ ≤ d + Real.log H := add_le_add oneLeD le_rfl
      _ = _ := by rw [mul_add, mul_one, mul_div_cancel₀ _ dPos.ne']
  have twoNonneg : (0 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ 2 * (d * m + (d * m) * Real.log H) :=
      mul_le_mul_of_nonneg_left (add_le_add (logSuccessorFactorialLeSuccessorMul m) le_rfl) twoNonneg
    _ = 2 * ((d * m) * (1 + Real.log H)) := by ring
    _ ≤ 2 * (d ^ 2 * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right coefficientLeSquare (add_nonneg zero_le_one logNonneg))
        twoNonneg
    _ ≤ 2 * (d ^ 2 * (d * (1 + Real.log H / d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left normalizedAbsorbs (sq_nonneg _))
        twoNonneg
    _ = 2 * d ^ 3 * (1 + Real.log H / d) := by ring

/-- The exact cubic inequality once the degree, relative height and
determinant bound from the earlier argument have been supplied. -/
theorem logFieldDiscriminantLeCubicHeightFromDeterminant {n m : ℕ} (α : Fin n → F) (H : ℝ)
    (degree : Module.finrank ℚ F = m + 1)
    (heightDef : H = relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F))
    (heightGeOne : 1 ≤ H)
    (determinantBound : |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) :
    Real.log |(discr F : ℝ)| ≤
      (cubicDiscriminantCoefficient n (m + 1) : ℝ) * (1 + generatorAbsoluteLogHeight α) := by
  rw [generatorAbsoluteLogHeightOfRelative α H degree heightDef]
  exact (logDiscriminantAbsLeFactorialAndHeight H heightGeOne determinantBound).trans (by
    simpa [cubicDiscriminantCoefficient] using factorialAndHeightLeCubicBudget m heightGeOne)

end CubicDiscriminantTeaching
