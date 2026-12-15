module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Notes.NumberFieldHeightExtension.Proof

@[expose] public section

/-!
# Height bounds for a span descended to the base field

A nonzero minor supplies pivot columns. Normalize the rows so those columns
determine every row in the span. Galois conjugation preserves the span and hence
the normalized rows. Cramer's rule then controls their heights over the base field.
-/

namespace GaloisHeightDescentTeaching

open NumberField Height Module

private theorem logHeightZeroOfCubeFixed {K ι : Type} [Field K] [AdmissibleAbsValues K]
    [Finite ι] (x : ι → K) (cubeFixed : x ^ 3 = x) : logHeight x = 0 := by
  have heightCube := mulHeight_pow x 3
  rw [cubeFixed] at heightCube
  have heightAtLeastOne := one_le_mulHeight x
  have heightOne : mulHeight x = 1 := by
    nlinarith [mul_le_mul heightAtLeastOne heightAtLeastOne zero_le_one (by linarith)]
  simp [logHeight_eq_log_mulHeight, heightOne]

/-- View the two determinant expansions as two linear combinations of row products.
Only signed unit coefficients occur, so the coefficient array has height zero. -/
private theorem pairOfMinorHeights {K : Type} [Field K] [AdmissibleAbsValues K] {s : ℕ}
    {β : Type} [Fintype β] (r : Fin s → β → K) (rowsNonzero : ∀ i, r i ≠ 0)
    (c₀ c₁ : Fin s → β) :
    logHeight ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] ≤
      totalWeight K * Real.log (s.factorial * 2) + ∑ i, logHeight (r i) := by
  classical
  let columns : Fin 2 → Fin s → β := ![c₀, c₁]
  let allRowProducts : (Fin s → β) → K := fun I => ∏ i, r i (I i)
  let determinantTerms : Equiv.Perm (Fin s) × Fin 2 → K :=
    fun p => allRowProducts (columns p.2 ∘ p.1)
  let signs : Fin 2 × (Equiv.Perm (Fin s) × Fin 2) → K :=
    fun q => if q.1 = q.2.2 then ((Equiv.Perm.sign q.2.1 : ℤ) : K) else 0
  have expandMinor (j : Fin 2) :
      (Matrix.of fun i k => r i (columns j k)).det =
        ∑ p, signs (j, p) * determinantTerms p := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [signs, determinantTerms, allRowProducts, ite_mul]
  have expandBoth :
      ![(Matrix.of fun i k => r i (c₀ k)).det, (Matrix.of fun i k => r i (c₁ k)).det] =
        fun j => ∑ p, signs (j, p) * determinantTerms p := by
    funext j
    fin_cases j
    · simpa [columns] using expandMinor 0
    · simpa [columns] using expandMinor 1
  have signHeight : logHeight signs = 0 := by
    refine logHeightZeroOfCubeFixed signs (funext fun q => ?_)
    simp only [Pi.pow_apply, signs]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign q.2.1) with signOne | signNegOne
      · simp [signOne]
      · norm_num [signNegOne]
    · simp
  have termHeight : logHeight determinantTerms ≤ ∑ i, logHeight (r i) := by
    calc
      logHeight determinantTerms ≤ logHeight allRowProducts :=
        logHeight_comp_le (fun p : Equiv.Perm (Fin s) × Fin 2 => columns p.2 ∘ p.1) allRowProducts
      _ = ∑ i, logHeight (r i) := logHeight_fun_prod_eq (ι := fun _ => β) rowsNonzero
  have termCount : Nat.card (Equiv.Perm (Fin s) × Fin 2) = s.factorial * 2 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [expandBoth]
  have linearEstimate := logHeight_linearMap_apply_le signs determinantTerms
  rw [termCount, signHeight] at linearEstimate
  push_cast at linearEstimate
  linarith

private theorem logTwiceFactorialLeSquare {s : ℕ} (sizePositive : 1 ≤ s) :
    Real.log (s.factorial * 2) ≤ s ^ 2 := by
  have oneLeSize : (1 : ℝ) ≤ s := by exact_mod_cast sizePositive
  have factorialLe : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by
    exact_mod_cast Nat.factorial_le_pow s
  have logTwoLe : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have logSizeLe : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  calc
    Real.log (s.factorial * 2) ≤ Real.log (2 * (s : ℝ) ^ s) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + s * Real.log s := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 1 + s * (s - 1) := by gcongr
    _ ≤ s ^ 2 := by nlinarith

/-- Apply the tuple formula for extension of scalars to the pair `(y,1)`. -/
private theorem scalarLogHeightScales {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (y : F) :
    logHeight₁ (algebraMap F L y) = finrank F L * logHeight₁ y := by
  have mapPair : (fun i => algebraMap F L (![y, 1] i)) = ![algebraMap F L y, 1] := by
    funext i
    fin_cases i <;> simp
  have heightScaling := NumberFieldHeightExtensionTeaching.logarithmicHeightScalesInExtension
    (L := L) ![y, 1]
  rw [mapPair] at heightScaling
  simpa only [logHeight₁_eq_logHeight] using heightScaling

/-- Independent rows give a spanning family of columns in a square-dimensional space;
extract a basis of columns to obtain an invertible pivot minor. -/
private theorem existsNonzeroPivotMinor {L β : Type} [Field L] [Fintype β] {s : ℕ}
    (r : Fin s → β → L) (rowsIndependent : LinearIndependent L r) :
    ∃ c : Fin s → β, Function.Injective c ∧ (Matrix.of fun i k => r i (c k)).det ≠ 0 := by
  classical
  let rows : Matrix (Fin s) β L := Matrix.of r
  have fullRowRank : rows.rank = s := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card rowsIndependent).trans (Fintype.card_fin s)
  have columnsSpan : Submodule.span L (Set.range rows.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, fullRowRank, Module.finrank_fin_fun]
  obtain ⟨κ, chosen, chosenInjective, sameSpan, chosenIndependent⟩ :=
    exists_linearIndependent' L rows.col
  rw [columnsSpan] at sameSpan
  let columnBasis : Basis κ L (Fin s → L) := Basis.mk chosenIndependent (by rw [sameSpan])
  let reindex : κ ≃ Fin s := columnBasis.indexEquiv (Pi.basisFun L (Fin s))
  refine ⟨chosen ∘ reindex.symm, chosenInjective.comp reindex.symm.injective, ?_⟩
  have pivotColumnsIndependent :
      LinearIndependent L (Matrix.of fun i k => r i ((chosen ∘ reindex.symm) k)).col := by
    change LinearIndependent L ((rows.col ∘ chosen) ∘ reindex.symm)
    exact chosenIndependent.comp reindex.symm reindex.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 pivotColumnsIndependent)).ne_zero

/-- The matrix equation gives a reconstruction rule on each generating row. By
linearity, the same pivot-coordinate rule holds on the whole row span. -/
private theorem reconstructRowFromPivots {L β : Type} [Field L] {s : ℕ}
    (r : Fin s → β → L) (c : Fin s → β) (W : Matrix (Fin s) β L)
    (solves : (Matrix.of fun i k => r i (c k)) * W = Matrix.of r)
    {u : β → L} (inSpan : u ∈ Submodule.span L (Set.range r)) (b : β) :
    (∑ k, u (c k) * W k b) = u b := by
  refine Submodule.span_induction (p := fun row _ => (∑ k, row (c k) * W k b) = row b)
    ?_ ?_ ?_ ?_ inSpan
  · rintro _ ⟨i, rfl⟩
    exact congrFun (congrFun solves i) b
  · simp
  · intro x y _ _ reconstructX reconstructY
    change (∑ k, (x (c k) + y (c k)) * W k b) = x b + y b
    simp only [add_mul, Finset.sum_add_distrib, reconstructX, reconstructY]
  · intro a x _ reconstructX
    change (∑ k, (a * x (c k)) * W k b) = a * x b
    rw [← reconstructX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- Multiplying on the left changes rows by linear combinations. -/
private theorem spanOfLeftMatrixProductLe {L β : Type} [Field L] {s : ℕ}
    (C : Matrix (Fin s) (Fin s) L) (B : Matrix (Fin s) β L) :
    Submodule.span L (Set.range (C * B)) ≤ Submodule.span L (Set.range B) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have rowCombination : (C * B) i = ∑ k, C i k • B k := by
    funext b
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [rowCombination]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Descend a Galois-stable spanning family while keeping an explicit height bound
on every descended coordinate. The extra quadratic term pays for determinant expansion. -/
theorem existsBaseFieldSpanningFamilyOfBoundedHeight
    {F L α β : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    [IsGalois F L] [Fintype α] [Fintype β] (v : α → β → L)
    (galoisStable : ∀ (σ : L ≃ₐ[F] L) a, ∃ a', ∀ b, σ (v a b) = v a' b)
    (h : ℝ) (rowHeightBound : ∀ a, logHeight (v a) ≤ h) :
    ∃ (s : ℕ) (w : Fin s → β → F), s ≤ Fintype.card β ∧
      Submodule.span L (Set.range fun i b => algebraMap F L (w i b)) = Submodule.span L (Set.range v) ∧
      ∀ i b, finrank F L * logHeight₁ (w i b) ≤ s * h + s ^ 2 * finrank ℚ L := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  obtain ⟨κ, chosen, chosenInjective, chosenSpan, chosenIndependent⟩ :=
    exists_linearIndependent' L v
  have : Finite κ := Finite.of_injective chosen chosenInjective
  set s := Nat.card κ
  let reindex : κ ≃ Fin s := Finite.equivFin κ
  let r : Fin s → β → L := fun i => v (chosen (reindex.symm i))
  have rowsIndependent : LinearIndependent L r :=
    chosenIndependent.comp reindex.symm reindex.symm.injective
  have chosenRowsSpan : Submodule.span L (Set.range r) = Submodule.span L (Set.range v) := by
    rw [← chosenSpan]
    congr 1
    ext y
    simp only [Set.mem_range, Function.comp_apply, r]
    exact ⟨fun ⟨i, hi⟩ => ⟨reindex.symm i, hi⟩,
      fun ⟨k, hk⟩ => ⟨reindex k, by simpa using hk⟩⟩
  obtain ⟨c, pivotInjective, pivotDetNonzero⟩ := existsNonzeroPivotMinor r rowsIndependent
  let A : Matrix (Fin s) β L := Matrix.of r
  let N : Matrix (Fin s) (Fin s) L := Matrix.of fun i k => r i (c k)
  let W : Matrix (Fin s) β L := Matrix.of fun j b => N.cramer (fun i => r i b) j / N.det
  have pivotDetUnit : IsUnit N.det := isUnit_iff_ne_zero.2 pivotDetNonzero
  have solves : N * W = A := by
    ext i b
    have cramerAtRow := congrFun (Matrix.mulVec_cramer N (fun i => r i b)) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at cramerAtRow
    simp only [Matrix.mul_apply, W, A, Matrix.of_apply, mul_div_assoc', ← Finset.sum_div, cramerAtRow]
    exact mul_div_cancel_left₀ _ pivotDetNonzero
  have normalizedRows : W = N⁻¹ * A := by
    rw [← solves]
    exact (Matrix.nonsing_inv_mul_cancel_left N W pivotDetUnit).symm
  -- Both W and its conjugate solve the same invertible conjugated pivot system.
  have fixedEntries (σ : L ≃ₐ[F] L) (j : Fin s) (b : β) : σ (W j b) = W j b := by
    have conjugateInSpan (i : Fin s) : (fun k => σ (r i k)) ∈ Submodule.span L (Set.range r) := by
      obtain ⟨a', actionOnRow⟩ := galoisStable σ (chosen (reindex.symm i))
      rw [chosenRowsSpan]
      exact Submodule.subset_span ⟨a', funext fun k => (actionOnRow k).symm⟩
    have renamedSystem : N.map σ * W.map σ = A.map σ := by
      rw [← Matrix.map_mul, solves]
    have sameSystem : N.map σ * W = A.map σ := by
      ext i k
      exact reconstructRowFromPivots r c W solves (conjugateInSpan i) k
    have conjugateDetUnit : IsUnit (N.map σ).det := by
      have detMap : (N.map σ).det = σ N.det := by
        simpa using (RingHom.map_det (σ : L →+* L) N).symm
      rw [detMap]
      exact isUnit_iff_ne_zero.2 ((map_ne_zero σ).2 pivotDetNonzero)
    have conjugateRows : W.map σ = W := by
      have equalProducts := renamedSystem.trans sameSystem.symm
      rw [← Matrix.nonsing_inv_mul_cancel_left (N.map σ) (W.map σ) conjugateDetUnit,
        equalProducts, Matrix.nonsing_inv_mul_cancel_left (N.map σ) W conjugateDetUnit]
    exact congrFun (congrFun conjugateRows j) b
  have entriesOverBaseField (j : Fin s) (b : β) : W j b ∈ Set.range (algebraMap F L) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => fixedEntries σ j b
  choose w descends using entriesOverBaseField
  refine ⟨s, w, ?_, ?_, ?_⟩
  · simpa using Fintype.card_le_of_injective c pivotInjective
  · have descendedRows : (fun i b => algebraMap F L (w i b)) = W := by
      funext i b
      exact descends i b
    rw [descendedRows, ← chosenRowsSpan]
    apply le_antisymm
    · calc
        Submodule.span L (Set.range W) = Submodule.span L (Set.range (N⁻¹ * A)) := by
          rw [normalizedRows]
        _ ≤ Submodule.span L (Set.range r) := spanOfLeftMatrixProductLe N⁻¹ A
    · calc
        Submodule.span L (Set.range r) = Submodule.span L (Set.range (N * W)) := by
          rw [solves]
          rfl
        _ ≤ Submodule.span L (Set.range W) := spanOfLeftMatrixProductLe N W
  · intro j b
    -- Cramer's quotient changes just the pivot column indexed by j.
    have cramerRatio : W j b = (Matrix.of fun i k => r i (Function.update c j b k)).det /
        (Matrix.of fun i k => r i (c k)).det := by
      simp only [W, Matrix.of_apply, Matrix.cramer_apply]
      congr 2
      ext i k
      simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply, N]
      split_ifs <;> rfl
    rw [← scalarLogHeightScales (L := L), descends j b, cramerRatio, logHeight₁_div_eq_logHeight]
    refine (pairOfMinorHeights r (fun i => rowsIndependent.ne_zero i) _ c).trans ?_
    have sumOfRows : ∑ i, logHeight (r i) ≤ s * h := by
      calc
        ∑ i, logHeight (r i) ≤ ∑ _i : Fin s, h :=
          Finset.sum_le_sum fun i _ => rowHeightBound _
        _ = s * h := by simp
    rw [totalWeight_eq_finrank]
    have combinatorialCost : (finrank ℚ L : ℝ) * Real.log (s.factorial * 2) ≤ finrank ℚ L * s ^ 2 :=
      mul_le_mul_of_nonneg_left (logTwiceFactorialLeSquare (Fin.pos j)) (Nat.cast_nonneg _)
    linarith

end GaloisHeightDescentTeaching
