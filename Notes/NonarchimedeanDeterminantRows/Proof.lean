module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-!
# The determinant valuation as a minimum row bound

The ultrametric inequality bounds each determinant by a product of row
maxima. A determinant-one change of rows attains the bound, using a zero row
in the singular case and a diagonal matrix in the invertible case.
-/

namespace NonarchimedeanDeterminantRowsTeaching

open scoped NNReal

noncomputable section

variable {F : Type} [Field F] {r : ℕ}

-- project-02 · P.M86581 · lines 13–21 · adapted
/-- Each permutation term picks one entry per row; the signs do not affect its valuation. -/
theorem valuationDetLeProductOfRowMaxima (b : Valuation F ℝ≥0) (g : Matrix (Fin r) (Fin r) F) :
    b g.det ≤ ∏ i, Finset.univ.sup fun j => b (g i j) := by
  -- The determinant formula indexes by columns. Transpose to index by rows.
  rw [← Matrix.det_transpose g, Matrix.det_apply]
  refine b.map_sum_le fun σ _ => ?_
  have ignoreSign : b (Equiv.Perm.sign σ • ∏ i, g.transpose (σ i) i) =
      b (∏ i, g.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [ignoreSign, map_prod]
  exact Finset.prod_le_prod fun i _ =>
    Finset.le_sup (f := fun j => b (g i j)) (Finset.mem_univ (σ i))

-- project-02 · P.M86581 · lines 44–56 · adapted
/-- In a row replacement of the identity, the new diagonal entry is the
coefficient of the original row, hence is the new determinant. -/
private theorem detReplaceIdentityRow (k : Fin r) (w : Fin r → F) :
    ((1 : Matrix (Fin r) (Fin r) F).updateRow k w).det = w k := by
  have asCombination : w = ∑ j, w j • (1 : Matrix (Fin r) (Fin r) F) j := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ((1 : Matrix (Fin r) (Fin r) F).updateRow k w).det =
        ((1 : Matrix (Fin r) (Fin r) F).updateRow k
          (∑ j, w j • (1 : Matrix (Fin r) (Fin r) F) j)).det :=
      congrArg (fun row => ((1 : Matrix (Fin r) (Fin r) F).updateRow k row).det) asCombination
    _ = w k := by rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

private theorem zeroRowAfterSpecialLinearChange (g : Matrix (Fin r) (Fin r) F) (singular : g.det = 0) :
    ∃ h : Matrix.SpecialLinearGroup (Fin r) F, ∃ k, ∀ j, (h.1 * g) k j = 0 := by
  obtain ⟨w, wNonzero, leftKernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr singular
  obtain ⟨k, pivotNonzero⟩ := Function.ne_iff.mp wNonzero
  let normalized := (w k)⁻¹ • w
  have pivotOne : normalized k = 1 := inv_mul_cancel₀ pivotNonzero
  let u := (1 : Matrix (Fin r) (Fin r) F).updateRow k normalized
  have detOne : u.det = 1 := (detReplaceIdentityRow k normalized).trans pivotOne
  refine ⟨⟨u, detOne⟩, k, fun j => ?_⟩
  calc
    (u * g) k j = (w k)⁻¹ * Matrix.vecMul w g j := by
      simp only [u, normalized, Matrix.mul_apply, Matrix.updateRow_self, Matrix.vecMul,
        dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    _ = 0 := by simp [leftKernel]

-- project-02 · P.M86581 · lines 71–78 · adapted
private theorem valuationRowMaxOfDiagonal (b : Valuation F ℝ≥0) (d : Fin r → F) (i : Fin r) :
    (Finset.univ.sup fun j => b ((Matrix.diagonal d) i j)) = b (d i) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases same : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ same]
  · simpa using
      Finset.le_sup (f := fun j => b ((Matrix.diagonal d) i j)) (Finset.mem_univ i)

-- project-02 · P.M86581 · lines 39–78 · adapted
/-- A determinant-one row change makes the product of row maxima at most
the determinant valuation. Together with the lower bound this is attainment. -/
theorem existsDetOneRowChangeLeValuationDet (b : Valuation F ℝ≥0) (g : Matrix (Fin r) (Fin r) F) :
    ∃ h : Matrix.SpecialLinearGroup (Fin r) F,
      ∏ i, Finset.univ.sup (fun j => b ((h.1 * g) i j)) ≤ b g.det := by
  classical
  by_cases singular : g.det = 0
  · obtain ⟨h, k, zeroRow⟩ := zeroRowAfterSpecialLinearChange g singular
    refine ⟨h, ?_⟩
    have rowMaxZero : (Finset.univ.sup fun j => b ((h.1 * g) k j)) = 0 := by
      simp [zeroRow]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) rowMaxZero]
    exact zero_le
  · rcases isEmpty_or_nonempty (Fin r) with empty | ⟨⟨k⟩⟩
    · exact ⟨1, by simp [Matrix.det_isEmpty]⟩
    -- Give the diagonal target the same determinant as g.
    let d : Fin r → F := Pi.mulSingle k g.det
    have determinantOfDiagonal : (Matrix.diagonal d).det = g.det := by
      rw [Matrix.det_diagonal]
      simp [d]
    let changeOfRows := Matrix.diagonal d * g⁻¹
    have detOne : changeOfRows.det = 1 := by
      rw [Matrix.det_mul, determinantOfDiagonal, Matrix.det_nonsing_inv]
      simpa using mul_inv_cancel₀ singular
    have reachesDiagonal : changeOfRows * g = Matrix.diagonal d := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr singular), Matrix.mul_one]
    refine ⟨⟨changeOfRows, detOne⟩, le_of_eq ?_⟩
    change (∏ i, Finset.univ.sup (fun j => b ((changeOfRows * g) i j))) = b g.det
    rw [reachesDiagonal]
    simp only [valuationRowMaxOfDiagonal, ← map_prod, ← Matrix.det_diagonal, determinantOfDiagonal]

end

end NonarchimedeanDeterminantRowsTeaching
