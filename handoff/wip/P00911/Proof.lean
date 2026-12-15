module

public import P.Arithmetic.R.ReducedQuadraticFormComparisonBounds

@[expose] public section

noncomputable section

namespace SchurComplementReductionTeaching

open Matrix ArithmeticCore.HeightUnderFieldExtension

variable {g : ℕ}

-- project-03 · P.M00911 · lines 12–13 · adapted
/-- The lower-right block after eliminating the first pivot. -/
def scalarPivotComplement (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y i.succ 0 * Y 0 j.succ / Y 0 0

-- project-03 · P.M00911 · lines 20–39 · adapted
theorem scalarPivotComplementPositiveDefinite
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (positive : Y.PosDef) :
    (scalarPivotComplement Y).PosDef := by
  let a := Y 0 0
  have aNonzero : a ≠ 0 := positive.diag_pos.ne'
  have symmetric (i j : Fin (g + 1)) : Y j i = Y i j := by
    simpa using positive.isHermitian.apply i j
  -- Send x to (-rᵀx/a, x). Its tail is still x, so this map is injective.
  let L : Matrix (Fin (g + 1)) (Fin g) ℝ := of fun i j =>
    Fin.cons (-Y 0 j.succ / a) (fun k : Fin g => if k = j then 1 else 0) i
  have recoverTail (x : Fin g → ℝ) (i : Fin g) : (L *ᵥ x) i.succ = x i := by
    simp [L, mulVec, dotProduct]
  have injective : Function.Injective L.mulVec := by
    intro x y same
    funext i
    simpa only [recoverTail] using congrFun same i.succ
  have compression : scalarPivotComplement Y = Lᴴ * Y * L := by
    ext i j
    simp only [scalarPivotComplement, conjTranspose_eq_transpose_of_trivial, mul_apply,
      transpose_apply, L, of_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [symmetric 0 i.succ]
    field_simp [a, aNonzero]
    <;> ring
  rw [compression]
  exact positive.conjTranspose_mul_mul_same injective

-- project-03 · P.M00911 · lines 15–18 · adapted
private theorem weightedGramEntry {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    (Nᵀ * diagonal d * N) i j = ∑ k, N k i * d k * N k j := by
  rw [mul_apply]
  simp [mul_diagonal]

-- project-03 · P.M00911 · lines 49–50, 97–116 · adapted
/-- Put a single top row over the tail factor; all other first-column entries are zero. -/
private def addPivotRow (r : Fin g → ℝ) (N : Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
  of (Fin.cons (Fin.cons 1 r) fun i => Fin.cons 0 (N i))

private def zeroBorder (S : Matrix (Fin g) (Fin g) ℝ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
  of (Fin.cons 0 fun i => Fin.cons 0 (S i))

/-- The bordered weighted Gram form is one rank-one contribution plus the tail form. -/
private theorem borderedGramEntry (a : ℝ) (r : Fin g → ℝ)
    (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (i j : Fin (g + 1)) :
    ((addPivotRow r N)ᵀ * diagonal (Fin.cons a d) * addPivotRow r N) i j =
      Fin.cons 1 r i * a * Fin.cons 1 r j + zeroBorder (Nᵀ * diagonal d * N) i j := by
  rw [weightedGramEntry, Fin.sum_univ_succ]
  simp only [addPivotRow, of_apply, Fin.cons_zero, Fin.cons_succ]
  congr 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [zeroBorder, weightedGramEntry]

-- project-03 · P.M00911 · lines 84–92 · adapted
private theorem firstTailPivotIsDiagonal (nonempty : 0 < g)
    {N : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ)
    (unitDiagonal : ∀ i, N i i = 1) (zeroBelow : ∀ i j, j < i → N i j = 0) :
    (Nᵀ * diagonal d * N) ⟨0, nonempty⟩ ⟨0, nonempty⟩ = d ⟨0, nonempty⟩ := by
  let first : Fin g := ⟨0, nonempty⟩
  rw [weightedGramEntry, Finset.sum_eq_single first]
  · simp [first, unitDiagonal]
  · intro k _ notFirst
    have strictlyBelow : first < k := by
      exact Nat.pos_of_ne_zero fun h => notFirst (Fin.ext h)
    simp [zeroBelow k first strictlyBelow]
  · simp

-- project-03 · P.M00911 · lines 41–116 · adapted
theorem liftTriangularReductionFromComplement
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (symmetric : Y.IsSymm) (pivotPositive : 0 < Y 0 0)
    (tailReduced : IsTriangularReduced (scalarPivotComplement Y))
    (smallRow : ∀ j : Fin g, |Y 0 j.succ| ≤ Y 0 0 / 2)
    (firstPivotComparison : ∀ hg : 0 < g, Y 0 0 ≤ 2 * scalarPivotComplement Y ⟨0, hg⟩ ⟨0, hg⟩) :
    IsTriangularReduced Y := by
  obtain ⟨N, d, unitDiagonal, zeroBelow, smallAbove, positiveTail, adjacentTail, tailGram⟩ := tailReduced
  let a := Y 0 0
  let r : Fin g → ℝ := fun j => Y 0 j.succ / a
  refine ⟨addPivotRow r N, Fin.cons a d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases <;> simp [addPivotRow, unitDiagonal]
  · intro i j below
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j below).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [addPivotRow]
      | succ j => simpa [addPivotRow] using zeroBelow i j (Fin.succ_lt_succ_iff.mp below)
  · intro i j above
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ above).elim
      | succ j =>
        change |Y 0 j.succ / a| ≤ 1 / 2
        rw [abs_div, abs_of_pos pivotPositive, div_le_iff₀ pivotPositive]
        linarith [smallRow j]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ above).elim
      | succ j => simpa [addPivotRow] using smallAbove i j (Fin.succ_lt_succ_iff.mp above)
  · intro i
    cases i using Fin.cases
    | zero => exact pivotPositive
    | succ i => exact positiveTail i
  · intro i j adjacent
    cases j using Fin.cases with
    | zero => simp at adjacent
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        let j₀ : Fin g := ⟨0, j.pos⟩
        have jIsFirst : j = j₀ := Fin.ext (by simpa [j₀] using adjacent.symm)
        have tailFirst : scalarPivotComplement Y j₀ j₀ = d j₀ := by
          rw [tailGram]
          exact firstTailPivotIsDiagonal j.pos d unitDiagonal zeroBelow
        change a ≤ 2 * d j
        rw [jIsFirst, ← tailFirst]
        exact firstPivotComparison j.pos
      | succ i => simpa using adjacentTail i j (by simpa using adjacent)
  · ext i j
    rw [borderedGramEntry, ← tailGram]
    have aNonzero : Y 0 0 ≠ 0 := pivotPositive.ne'
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [zeroBorder, of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, a, r,
        one_mul, mul_one, add_zero, scalarPivotComplement] <;>
      simp only [symmetric.apply] <;> field_simp [aNonzero] <;> ring

end SchurComplementReductionTeaching
