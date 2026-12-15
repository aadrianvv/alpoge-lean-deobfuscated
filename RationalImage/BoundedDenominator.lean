import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Clear a rational column span with one bounded denominator

Choose independent columns spanning the image and enough independent rows
to form a nonsingular square minor. Its determinant is an integer depending
only on the matrix, not on the target vector. On the chosen rows, multiplication
by the adjugate sends a target vector to the selected rational coefficients
times that determinant. Those coefficients already describe the target on
every row, so extending the scaled coefficients by zero solves the entire
integer system.

An adjugate entry is a determinant with one row replaced by a coordinate
row. Both the original and the modified minor are covered by the same
entry bound H + 1 and the same ambient determinant bound.

Source: [project-03 P.M10051, lines 15–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M10051.lean#L15-L150).
This clears denominators for rationally attainable integral vectors; it
does not assert that the original, unscaled vector has integer coefficients.
-/

noncomputable section

namespace RationalImageTeaching

open ArithmeticCore.Roth2.Subspace2
open Matrix

-- Project 03 · P.M10051 · lines 15–23
private theorem determinantOfBoundedMinor {size rows height : ℕ} (sizeLeRows : size ≤ rows)
    (minor : Matrix (Fin size) (Fin size) ℤ) (entriesBounded : ∀ i j, |minor i j| ≤ (height + 1 : ℤ)) :
    |minor.det| ≤ (minorDeterminantBound rows height : ℤ) := by
  have leibnizBound := Matrix.det_le (abv := AbsoluteValue.abs) entriesBounded
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at leibnizBound
  refine leibnizBound.trans ?_
  have factorialBound : size.factorial ≤ rows.factorial := Nat.factorial_le sizeLeRows
  have powerBound : (height + 1) ^ size ≤ (height + 1) ^ rows :=
    Nat.pow_le_pow_right (Nat.succ_pos height) sizeLeRows
  change (size.factorial : ℤ) * ((height : ℤ) + 1) ^ size ≤
    ((rows.factorial * (height + 1) ^ rows : ℕ) : ℤ)
  exact_mod_cast Nat.mul_le_mul factorialBound powerBound

-- Project 03 · P.M10051 · lines 25–66
private theorem nonsingularMinorWithSpanningColumns {rows columns : ℕ}
    (matrix : Matrix (Fin rows) (Fin columns) ℚ) :
    ∃ (size : ℕ) (selectRow : Fin size → Fin rows) (selectColumn : Fin size → Fin columns),
      Function.Injective selectRow ∧ Function.Injective selectColumn ∧
        (matrix.submatrix selectRow selectColumn).det ≠ 0 ∧
        ∀ column, matrix.col column ∈ Submodule.span ℚ (Set.range fun i => matrix.col (selectColumn i)) := by
  -- Pick a basis among the columns and give it a finite indexing type.
  obtain ⟨columnBasis, columnIndex, columnIndexInjective, columnSpan, independentColumns⟩ :=
    exists_linearIndependent' ℚ matrix.col
  have : Finite columnBasis := Finite.of_injective columnIndex columnIndexInjective
  let _ : Fintype columnBasis := Fintype.ofFinite columnBasis
  let size := Fintype.card columnBasis
  let enumerateColumns : Fin size ≃ columnBasis := (Fintype.equivFin columnBasis).symm
  let selectColumn : Fin size → Fin columns := columnIndex ∘ enumerateColumns
  have selectColumnInjective : Function.Injective selectColumn :=
    columnIndexInjective.comp enumerateColumns.injective
  have selectedColumnsIndependent : LinearIndependent ℚ (matrix.col ∘ selectColumn) :=
    independentColumns.comp enumerateColumns enumerateColumns.injective
  have columnRange : Set.range (fun i => matrix.col (selectColumn i)) = Set.range (matrix.col ∘ columnIndex) :=
    enumerateColumns.surjective.range_comp (matrix.col ∘ columnIndex)
  let restricted : Matrix (Fin rows) (Fin size) ℚ := matrix.submatrix id selectColumn
  have restrictedColumns : restricted.col = matrix.col ∘ selectColumn := by
    ext j i
    simp [restricted]
  -- Full column rank gives full row span in the smaller coordinate space.
  have restrictedRank : restricted.rank = size := by
    rw [Matrix.rank_eq_finrank_span_cols, restrictedColumns, finrank_span_eq_card selectedColumnsIndependent,
      Fintype.card_fin]
  have rowsSpanAll : Submodule.span ℚ (Set.range restricted.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, restrictedRank, Module.finrank_fin_fun]
  obtain ⟨rowBasis, rowIndex, rowIndexInjective, rowSpan, independentRows⟩ :=
    exists_linearIndependent' ℚ restricted.row
  have : Finite rowBasis := Finite.of_injective rowIndex rowIndexInjective
  let _ : Fintype rowBasis := Fintype.ofFinite rowBasis
  let basis := Module.Basis.mk independentRows (rowSpan.trans rowsSpanAll).ge
  have basisSize : Fintype.card (Fin size) = Fintype.card rowBasis := by
    rw [← Module.finrank_eq_card_basis basis, Module.finrank_fin_fun, Fintype.card_fin]
  let enumerateRows : Fin size ≃ rowBasis := Fintype.equivOfCardEq basisSize
  let selectRow : Fin size → Fin rows := rowIndex ∘ enumerateRows
  refine ⟨size, selectRow, selectColumn, rowIndexInjective.comp enumerateRows.injective,
    selectColumnInjective, ?_, ?_⟩
  · have minorRows : (matrix.submatrix selectRow selectColumn).row =
        (restricted.row ∘ rowIndex) ∘ enumerateRows := by
      ext i j
      simp [restricted, selectRow]
    have minorRowsIndependent : LinearIndependent ℚ (matrix.submatrix selectRow selectColumn).row := by
      rw [minorRows]
      exact independentRows.comp enumerateRows enumerateRows.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp minorRowsIndependent)).ne_zero
  · intro column
    rw [columnRange, columnSpan]
    exact Submodule.subset_span ⟨column, rfl⟩

-- Project 03 · P.M10051 · lines 83–94, factored
private theorem adjugateOfBoundedMinor {size rows height : ℕ} (sizeLeRows : size ≤ rows)
    (minor : Matrix (Fin size) (Fin size) ℤ) (entriesBounded : ∀ i j, |minor i j| ≤ (height + 1 : ℤ)) :
    ∀ i j, |minor.adjugate i j| ≤ (minorDeterminantBound rows height : ℤ) := by
  intro i j
  rw [adjugate_apply]
  apply determinantOfBoundedMinor sizeLeRows
  intro row column
  rw [updateRow_apply]
  split_ifs
  · -- Every coordinate of the replacement row is either zero or one.
    rw [Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
  · exact entriesBounded row column

-- Project 03 · P.M10051 · lines 130–135, factored
private def extendColumnCoordinates {size columns : ℕ} (selectColumn : Fin size → Fin columns)
    (coordinates : Fin size → ℤ) (column : Fin columns) : ℤ :=
  ∑ i, if selectColumn i = column then coordinates i else 0

private theorem extendedCoordinatesDotProduct {size columns : ℕ} (selectColumn : Fin size → Fin columns)
    (coordinates : Fin size → ℤ) (row : Fin columns → ℤ) :
    ∑ column, row column * extendColumnCoordinates selectColumn coordinates column =
      ∑ i, row (selectColumn i) * coordinates i := by
  simp only [extendColumnCoordinates, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

-- Project 03 · P.M10051 · lines 68–150
/-- One bounded integer multiplier clears all integral vectors in the rational column span. -/
theorem clearRationalColumnSpanDenominators : BoundedRationalImageDenominator := by
  intro rows columns height entries entriesBounded
  let rationalMatrix : Matrix (Fin rows) (Fin columns) ℚ := fun row col => (entries row col : ℚ)
  obtain ⟨size, selectRow, selectColumn, rowsInjective, columnsInjective, minorNonsingular, columnsSpan⟩ :=
    nonsingularMinorWithSpanningColumns rationalMatrix
  have sizeLeRows : size ≤ rows := by simpa using Fintype.card_le_of_injective selectRow rowsInjective
  let integerMinor : Matrix (Fin size) (Fin size) ℤ := fun i j => entries (selectRow i) (selectColumn j)
  let rationalMinor : Matrix (Fin size) (Fin size) ℚ := rationalMatrix.submatrix selectRow selectColumn
  have castMinor : (Int.castRingHom ℚ).mapMatrix integerMinor = rationalMinor := by ext i j; rfl
  have minorEntriesBounded (i j : Fin size) : |integerMinor i j| ≤ (height + 1 : ℤ) :=
    (entriesBounded _ _).trans (by omega)
  have castDeterminant : (integerMinor.det : ℚ) = rationalMinor.det := by
    rw [← castMinor]
    exact (Int.castRingHom ℚ).map_det integerMinor
  have castAdjugate (i j : Fin size) : (integerMinor.adjugate i j : ℚ) = rationalMinor.adjugate i j := by
    rw [← castMinor, ← RingHom.map_adjugate]
    simp
  have adjugateBound := adjugateOfBoundedMinor sizeLeRows integerMinor minorEntriesBounded
  have denominatorNonzero : integerMinor.det ≠ 0 := by
    intro determinantZero
    apply minorNonsingular
    rw [← castDeterminant, determinantZero, Int.cast_zero]
  -- The determinant is chosen before the target, so the multiplier is uniform.
  refine ⟨integerMinor.det, denominatorNonzero,
    determinantOfBoundedMinor sizeLeRows integerMinor minorEntriesBounded, ?_⟩
  rintro target targetHeight targetBounded ⟨rationalCoordinates, representsTarget⟩
  have targetInSelectedSpan : (fun row => (target row : ℚ)) ∈
      Submodule.span ℚ (Set.range fun i => rationalMatrix.col (selectColumn i)) := by
    have targetAsColumnSum : (fun row => (target row : ℚ)) =
        ∑ column, rationalCoordinates column • rationalMatrix.col column := by
      ext row
      simp [representsTarget row, Finset.sum_apply, rationalMatrix, mul_comm]
      rfl
    rw [targetAsColumnSum]
    exact Submodule.sum_mem _ fun column _ => Submodule.smul_mem _ _ (columnsSpan column)
  obtain ⟨coordinates, selectedRepresentation⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp targetInSelectedSpan
  have targetAtRow (row : Fin rows) : (target row : ℚ) =
      ∑ i, rationalMatrix row (selectColumn i) * coordinates i := by
    have representedAtRow := congrFun selectedRepresentation row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply] at representedAtRow
    rw [← representedAtRow]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- On the selected rows, the adjugate recovers the coordinates times the determinant.
  let scaledCoordinates : Fin size → ℤ := fun i => ∑ j, integerMinor.adjugate i j * target (selectRow j)
  have selectedTarget : (fun j => (target (selectRow j) : ℚ)) = rationalMinor *ᵥ coordinates := by
    ext j
    simp [mulVec, dotProduct, targetAtRow, rationalMinor]
  have adjugateScales : rationalMinor.adjugate *ᵥ (fun j => (target (selectRow j) : ℚ)) =
      rationalMinor.det • coordinates := by
    rw [selectedTarget, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have scaledCoordinate (i : Fin size) : (scaledCoordinates i : ℚ) =
      rationalMinor.det * coordinates i := by
    have entryEquality := congrFun adjugateScales i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at entryEquality
    rw [← entryEquality]
    simp [scaledCoordinates, castAdjugate]
  have scaledCoordinatesBound (i : Fin size) :
      |scaledCoordinates i| ≤ (rows : ℤ) * minorDeterminantBound rows height * targetHeight := by
    calc
      |scaledCoordinates i| ≤ ∑ j, |integerMinor.adjugate i j * target (selectRow j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin size, (minorDeterminantBound rows height : ℤ) * targetHeight :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (adjugateBound i j) (targetBounded _) (abs_nonneg _) (by positivity)
      _ = (size : ℤ) * minorDeterminantBound rows height * targetHeight := by simp [Finset.sum_const]; ring
      _ ≤ (rows : ℤ) * minorDeterminantBound rows height * targetHeight := by gcongr
  -- The same rational coordinates describe every row, not just the chosen rows.
  let solution := extendColumnCoordinates selectColumn scaledCoordinates
  refine ⟨solution, fun row => ?_, fun column => ?_⟩
  · change ∑ col, entries row col * extendColumnCoordinates selectColumn scaledCoordinates col =
        integerMinor.det * target row
    rw [extendedCoordinatesDotProduct]
    have equalityOverRationals :
        ((∑ i, entries row (selectColumn i) * scaledCoordinates i : ℤ) : ℚ) =
          ((integerMinor.det * target row : ℤ) : ℚ) := by
      rw [Int.cast_sum, Int.cast_mul, castDeterminant, targetAtRow row, Finset.mul_sum]
      simp_rw [Int.cast_mul, scaledCoordinate]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show rationalMatrix row (selectColumn i) = (entries row (selectColumn i) : ℚ) from rfl]
        ring
    exact_mod_cast equalityOverRationals
  · by_cases selected : ∃ i, selectColumn i = column
    · obtain ⟨i, rfl⟩ := selected
      have agrees : solution (selectColumn i) = scaledCoordinates i := by
        simp [solution, extendColumnCoordinates, columnsInjective.eq_iff]
      rw [agrees]
      exact_mod_cast scaledCoordinatesBound i
    · have omitted (i : Fin size) : selectColumn i ≠ column := fun equality => selected ⟨i, equality⟩
      have vanishes : solution column = 0 := by simp [solution, extendColumnCoordinates, omitted]
      rw [vanishes, abs_zero]
      positivity

end RationalImageTeaching
