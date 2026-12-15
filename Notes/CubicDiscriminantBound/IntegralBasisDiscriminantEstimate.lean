import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.NormNum

/-!
# Discriminant bound from an embedded integral basis candidate

Source: [project-03 P.M36681:12–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L12-L72)
and [446–454](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L446-L454).
A rational basis with integral entries need not be a basis of the ring of
integers. Its change-of-basis matrix from a genuine integral basis has
integer entries and nonzero determinant. The square of that determinant
is the factor relating the two discriminants. The discriminant of the
candidate basis is then the square of an embedding determinant.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

theorem complexDetNormLeFactorialMulPow {ι : Type} [Fintype ι] [DecidableEq ι]
    (matrix : Matrix ι ι ℂ) {bound : ℝ} (entryBound : ∀ i j, ‖matrix i j‖ ≤ bound) :
    ‖matrix.det‖ ≤ (Fintype.card ι).factorial * bound ^ Fintype.card ι := by
  let complexAbsoluteValue : AbsoluteValue ℂ ℝ :=
    IsAbsoluteValue.toAbsoluteValue (fun z : ℂ => ‖z‖)
  -- The determinant estimate sums the factorial many bounded Leibniz terms.
  have estimate : ‖matrix.det‖ ≤ (Fintype.card ι).factorial • bound ^ Fintype.card ι :=
    Matrix.det_le (A := matrix) (abv := complexAbsoluteValue) entryBound
  simpa only [nsmul_eq_mul] using estimate

variable {F : Type} [Field F] [NumberField F]

/-- Coordinates in the genuine integral basis provide a nonzero integer
determinant. The comparison uses its square, not an assertion that the
candidate basis spans the whole ring of integers over ℤ. -/
theorem existsNonzeroIntegerBasisDiscriminantFactor {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℚ F) (entriesIntegral : ∀ i, IsIntegral ℤ (basis i)) :
    ∃ basisChangeDet : ℤ, basisChangeDet ≠ 0 ∧
      Algebra.discr ℚ basis = (basisChangeDet : ℚ) ^ 2 * (discr F : ℚ) := by
  let indexEquiv := (integralBasis F).indexEquiv basis
  let integralQBasis := (integralBasis F).reindex indexEquiv
  let integerCoordinates : Matrix ι ι ℤ := fun i j =>
    (RingOfIntegers.basis F).repr (⟨basis j, entriesIntegral j⟩ : 𝓞 F) (indexEquiv.symm i)
  have coordinatesCast : integralQBasis.toMatrix basis = integerCoordinates.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, Matrix.map_apply]
    exact integralBasis_repr_apply (K := F) ⟨basis j, entriesIntegral j⟩ (indexEquiv.symm i)
  have detCast : (integralQBasis.toMatrix basis).det = (integerCoordinates.det : ℚ) := by
    rw [coordinatesCast, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl

  have inverseIdentity : integralQBasis.toMatrix basis * basis.toMatrix integralQBasis = 1 :=
    integralQBasis.toMatrix_mul_toMatrix_flip basis
  have determinantProduct :
      (integralQBasis.toMatrix basis).det * (basis.toMatrix integralQBasis).det = 1 := by
    rw [← Matrix.det_mul, inverseIdentity, Matrix.det_one]
  have integerDetNonzero : integerCoordinates.det ≠ 0 := by
    intro detZero
    rw [detCast, detZero, Int.cast_zero, zero_mul] at determinantProduct
    exact zero_ne_one determinantProduct

  have integralBasisDiscriminant : Algebra.discr ℚ integralQBasis = (discr F : ℚ) := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  refine ⟨integerCoordinates.det, integerDetNonzero, ?_⟩
  calc
    Algebra.discr ℚ basis =
        (integralQBasis.toMatrix basis).det ^ 2 * Algebra.discr ℚ integralQBasis := by
      have transformation := Algebra.discr_of_matrix_vecMul (A := ℚ)
        (⇑integralQBasis) (integralQBasis.toMatrix basis)
      rw [integralQBasis.toMatrix_map_vecMul basis] at transformation
      exact transformation
    _ = _ := by rw [detCast, integralBasisDiscriminant]

theorem fieldDiscriminantAbsLeIntegralBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℚ F) (entriesIntegral : ∀ i, IsIntegral ℤ (basis i)) :
    |(discr F : ℚ)| ≤ |Algebra.discr ℚ basis| := by
  obtain ⟨basisChangeDet, nonzero, discrEq⟩ :=
    existsNonzeroIntegerBasisDiscriminantFactor basis entriesIntegral
  have absDetGeOne : (1 : ℚ) ≤ |(basisChangeDet : ℚ)| := by
    exact_mod_cast Int.one_le_abs nonzero
  have squareGeOne : (1 : ℚ) ≤ (basisChangeDet : ℚ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ absDetGeOne
  rw [discrEq, abs_mul, abs_of_nonneg (sq_nonneg (basisChangeDet : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) squareGeOne

/-- The basis discriminant is the square of its embedding determinant.
Bound the matrix before squaring its norm. -/
theorem basisDiscriminantAbsLeEmbeddingBoundSquare {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℚ F) {bound : ℝ} (entryBound : ∀ (embedding : F →ₐ[ℚ] ℂ) i,
      ‖embedding (basis i)‖ ≤ bound) :
    |((Algebra.discr ℚ basis : ℚ) : ℝ)| ≤ ((Fintype.card ι).factorial * bound ^ Fintype.card ι) ^ 2 := by
  have sameCardinality : Fintype.card ι = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis basis]
  let enumerateEmbeddings := Fintype.equivOfCardEq sameCardinality
  let embeddingMatrix := Algebra.embeddingsMatrixReindex ℚ ℂ basis enumerateEmbeddings
  have detSquare : algebraMap ℚ ℂ (Algebra.discr ℚ basis) = embeddingMatrix.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ basis enumerateEmbeddings
  have detBound : ‖embeddingMatrix.det‖ ≤ (Fintype.card ι).factorial * bound ^ Fintype.card ι :=
    complexDetNormLeFactorialMulPow embeddingMatrix fun i j =>
      entryBound (enumerateEmbeddings j) i
  calc
    |((Algebra.discr ℚ basis : ℚ) : ℝ)| = ‖embeddingMatrix.det‖ ^ 2 := by
      rw [← norm_pow, ← detSquare, eq_ratCast, Complex.norm_ratCast]
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) detBound 2

/-- The field discriminant is bounded by the embedding determinant of any
rational basis whose entries are algebraic integers. -/
theorem fieldDiscriminantAbsLeEmbeddedIntegralBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℚ F) (entriesIntegral : ∀ i, IsIntegral ℤ (basis i)) {bound : ℝ}
    (entryBound : ∀ (embedding : F →ₐ[ℚ] ℂ) i, ‖embedding (basis i)‖ ≤ bound) :
    |(discr F : ℝ)| ≤ ((Fintype.card ι).factorial * bound ^ Fintype.card ι) ^ 2 := by
  calc
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ basis : ℚ) : ℝ)| := by
      exact_mod_cast fieldDiscriminantAbsLeIntegralBasis basis entriesIntegral
    _ ≤ _ := basisDiscriminantAbsLeEmbeddingBoundSquare basis entryBound

/-- The exact final determinant bound used before the logarithmic argument
in P.M36681. Integrality and the height bound are the two inputs. -/
theorem fieldDiscriminantAbsLeScaledBasisBound {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℚ F) {m : ℕ} (height : ℝ) (cardinality : Fintype.card ι = m + 1)
    (entriesIntegral : ∀ i, IsIntegral ℤ (basis i))
    (entryBound : ∀ (embedding : F →ₐ[ℚ] ℂ) i, ‖embedding (basis i)‖ ≤ height ^ m) :
    |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (height ^ m) ^ (m + 1)) ^ 2 := by
  simpa only [cardinality] using
    fieldDiscriminantAbsLeEmbeddedIntegralBasis basis entriesIntegral entryBound

end CubicDiscriminantTeaching
