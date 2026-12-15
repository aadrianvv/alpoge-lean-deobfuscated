import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The centralizer of a non-scalar 2×2 matrix

If the upper-right entry of `A` is nonzero, subtract a multiple of `A`
to make the corresponding entry of `M` vanish. Two commutation equations
then force the residual matrix to be scalar. Transposing treats a nonzero
lower-left entry. If `A` is diagonal, its two diagonal entries are
distinct and determine the coefficients by interpolation.
-/

namespace MatrixCentralizerTeaching

open scoped Matrix

-- Project 04 · P.M13680 · lines 16–21 · adapted
private theorem commutationEntry {F : Type*} [Field F] {A M : Matrix (Fin 2) (Fin 2) F}
    (commutes : Commute M A) (i j : Fin 2) :
    M i 0 * A 0 j + M i 1 * A 1 j = A i 0 * M 0 j + A i 1 * M 1 j := by
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
    congrArg (fun N : Matrix (Fin 2) (Fin 2) F => N i j) commutes.eq

-- Project 04 · P.M13680 · lines 49–56 · adapted
/-- After killing the upper-right entry, two commutation equations force
the opposite entry to vanish and the diagonal entries to agree. -/
private theorem scalarResidual {F : Type*} [Field F] {A X : Matrix (Fin 2) (Fin 2) F}
    (pivot : A 0 1 ≠ 0) (upperZero : X 0 1 = 0) (commutes : Commute X A) :
    X = X 0 0 • 1 := by
  have lowerProductZero : A 0 1 * X 1 0 = 0 := by
    have entry00 := commutationEntry commutes 0 0
    simp only [upperZero, zero_mul, add_zero, mul_comm (X 0 0) (A 0 0)] at entry00
    apply add_left_cancel (a := A 0 0 * X 0 0)
    simpa only [add_zero] using entry00.symm
  have lowerZero : X 1 0 = 0 := (mul_eq_zero.mp lowerProductZero).resolve_left pivot
  have diagonalProducts : A 0 1 * X 0 0 = A 0 1 * X 1 1 := by
    simpa only [upperZero, zero_mul, mul_zero, add_zero, zero_add, mul_comm (X 0 0) (A 0 1)] using
      commutationEntry commutes 0 1
  have diagonalEq : X 0 0 = X 1 1 := mul_left_cancel₀ pivot diagonalProducts
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperZero, lowerZero, diagonalEq]

-- Project 04 · P.M13680 · lines 49–56 · adapted
private theorem spanFromUpperCorner {F : Type*} [Field F] {A M : Matrix (Fin 2) (Fin 2) F}
    (pivot : A 0 1 ≠ 0) (commutes : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  let b := M 0 1 / A 0 1
  let residual := M - b • A
  have upperZero : residual 0 1 = 0 := by
    change M 0 1 - (M 0 1 / A 0 1) * A 0 1 = 0
    rw [div_mul_cancel₀ _ pivot, sub_self]
  have selfMultipleCommutes : Commute (b • A) A := by
    change (b • A) * A = A * (b • A)
    rw [Matrix.smul_mul, Matrix.mul_smul]
  have residualCommutes : Commute residual A := commutes.sub_left selfMultipleCommutes
  have residualScalar : residual = residual 0 0 • 1 :=
    scalarResidual pivot upperZero residualCommutes
  refine ⟨residual 0 0, b, ?_⟩
  calc
    M = residual + b • A := (sub_add_cancel _ _).symm
    _ = residual 0 0 • 1 + b • A := congrArg (fun N => N + b • A) residualScalar

-- Project 04 · P.M13680 · lines 22–40 · adapted
private theorem spanFromDiagonal {F : Type*} [Field F] {A M : Matrix (Fin 2) (Fin 2) F}
    (notScalar : ∀ s : F, A ≠ s • 1)
    (upperZero : A 0 1 = 0) (lowerZero : A 1 0 = 0) (commutes : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  have diagonalGap : A 0 0 - A 1 1 ≠ 0 := by
    intro gapZero
    apply notScalar (A 0 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperZero, lowerZero, ← sub_eq_zero.mp gapZero]
  have upperRelation : M 0 1 * A 1 1 = A 0 0 * M 0 1 := by
    simpa only [upperZero, mul_zero, zero_mul, zero_add, add_zero] using commutationEntry commutes 0 1
  have lowerRelation : M 1 0 * A 0 0 = A 1 1 * M 1 0 := by
    simpa only [lowerZero, mul_zero, zero_mul, zero_add, add_zero] using commutationEntry commutes 1 0
  have mUpperZero : M 0 1 = 0 := by
    refine (mul_eq_zero.mp (show M 0 1 * (A 0 0 - A 1 1) = 0 from ?_)).resolve_right diagonalGap
    rw [mul_sub, mul_comm (M 0 1) (A 0 0)]
    exact sub_eq_zero.mpr upperRelation.symm
  have mLowerZero : M 1 0 = 0 := by
    refine (mul_eq_zero.mp (show M 1 0 * (A 0 0 - A 1 1) = 0 from ?_)).resolve_right diagonalGap
    rw [mul_sub, mul_comm (M 1 0) (A 1 1)]
    exact sub_eq_zero.mpr lowerRelation
  -- With both matrices diagonal, interpolate between the two diagonal values.
  let b := (M 0 0 - M 1 1) / (A 0 0 - A 1 1)
  let a := M 0 0 - b * A 0 0
  have slopeMul : b * (A 0 0 - A 1 1) = M 0 0 - M 1 1 := div_mul_cancel₀ _ diagonalGap
  have firstDiag : a + b * A 0 0 = M 0 0 := sub_add_cancel _ _
  have secondDiag : a + b * A 1 1 = M 1 1 := calc
    a + b * A 1 1 = M 0 0 - b * (A 0 0 - A 1 1) := by dsimp only [a]; ring
    _ = M 1 1 := by rw [slopeMul]; ring
  refine ⟨a, b, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperZero, lowerZero, mUpperZero, mLowerZero, firstDiag, secondDiag]

-- Project 04 · P.M13680 · lines 13–56 · adapted
/-- Each matrix commuting with a non-scalar 2×2 matrix is a scalar
combination of the identity and that matrix. -/
theorem eqScalarAddMultipleOfCommute {F : Type*} [Field F]
    {A M : Matrix (Fin 2) (Fin 2) F} (notScalar : ∀ s : F, A ≠ s • 1)
    (commutes : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  by_cases upperZero : A 0 1 = 0
  · by_cases lowerZero : A 1 0 = 0
    · exact spanFromDiagonal notScalar upperZero lowerZero commutes
    · have transposedCommutes : Commute Mᵀ Aᵀ := by
        change Mᵀ * Aᵀ = Aᵀ * Mᵀ
        calc
          Mᵀ * Aᵀ = (A * M)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = (M * A)ᵀ := congrArg Matrix.transpose commutes.eq.symm
          _ = Aᵀ * Mᵀ := Matrix.transpose_mul _ _
      obtain ⟨a, b, span⟩ := spanFromUpperCorner (A := Aᵀ) (M := Mᵀ) lowerZero transposedCommutes
      refine ⟨a, b, ?_⟩
      simpa only [Matrix.transpose_transpose, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one] using congrArg Matrix.transpose span
  · exact spanFromUpperCorner upperZero commutes

end MatrixCentralizerTeaching
