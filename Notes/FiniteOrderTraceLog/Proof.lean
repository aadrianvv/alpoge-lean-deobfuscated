module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
Project-zeros P.M41335. Diagonalize a finite-order endomorphism, apply the
scalar logarithm series to each eigenvalue, and reassemble the trace and
determinant.
-/

namespace FiniteOrderTraceLogTeaching

open Complex

-- project-zeros · P.M41335 · lines 21–30 · w791809 · adapted
/-- Each column is the coordinate vector of one scaled basis vector. -/
theorem matrixInEigenbasisIsDiagonal {ι W : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] (basis : Module.Basis ι ℂ W) (A : Module.End ℂ W)
    (eigenvalue : ι → ℂ) (actsDiagonally : ∀ i, A (basis i) = eigenvalue i • basis i) :
    LinearMap.toMatrix basis basis A = Matrix.diagonal eigenvalue := by
  ext row col
  rw [LinearMap.toMatrix_apply, actsDiagonally, map_smul, Module.Basis.repr_self,
    Matrix.diagonal_apply]
  by_cases sameIndex : row = col
  · subst sameIndex
    simp
  · simp [sameIndex]

variable {W : Type} [AddCommGroup W] [Module ℂ W]

-- project-zeros · P.M41335 · lines 37–54 · adapted
/-- The annihilator X^n − 1 has simple roots in characteristic zero. -/
private theorem finiteOrderEigenbasis [FiniteDimensional ℂ W] (A : Module.End ℂ W) (period : ℕ)
    (periodNonzero : period ≠ 0) (returnsToIdentity : A ^ period = 1) :
    ∃ (ι : Type) (basis : Module.Basis ι ℂ W) (eigenvalue : ι → ℂ),
      ∀ i, A (basis i) = eigenvalue i • basis i := by
  have squarefree : Squarefree (Polynomial.X ^ period - Polynomial.C (1 : ℂ)) :=
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast periodNonzero)
      one_ne_zero).squarefree
  have semisimple : A.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero squarefree (by simp [returnsToIdentity])
  let eigenvectors : Set W := {v | ∃ value : ℂ, A v = value • v}
  obtain ⟨index, eachEigen, spansAllEigenvectors, independent⟩ :=
    exists_linearIndependent ℂ eigenvectors
  have spansSpace : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : index → W)) := by
    rw [Subtype.range_coe, spansAllEigenvectors, ← semisimple.iSup_eigenspace_eq_top]
    exact iSup_le fun value v belongs =>
      Submodule.subset_span ⟨value, Module.End.mem_eigenspace_iff.mp belongs⟩
  let basis : Module.Basis index ℂ W := Module.Basis.mk independent spansSpace
  have hasEigenvalue (i : index) : ∃ value : ℂ, A (basis i) = value • basis i := by
    rw [Module.Basis.mk_apply]
    exact eachEigen i.2
  choose eigenvalue represents using hasEigenvalue
  exact ⟨index, basis, eigenvalue, represents⟩

-- project-zeros · P.M41335 · lines 55–59 · adapted
private theorem powersOnEigenvector (A : Module.End ℂ W) (v : W) (value : ℂ)
    (actsByScalar : A v = value • v) (k : ℕ) :
    (A ^ k) v = value ^ k • v := by
  induction k with
  | zero => simp
  | succ k inductionHypothesis =>
    calc
      (A ^ (k + 1)) v = A ((A ^ k) v) := by
        rw [pow_succ', Module.End.mul_apply]
      _ = value ^ (k + 1) • v := by
        rw [inductionHypothesis, map_smul, actsByScalar, smul_smul, pow_succ]

-- project-zeros · P.M41335 · lines 67–69, 78–87 · adapted
/-- Sum the scalar unit-disk series and exponentiate the finite sum of logs. -/
private theorem sumScalarLogarithms {ι : Type} [Fintype ι] (eigenvalue : ι → ℂ)
    (z : ℂ) (insideDisk : ∀ i, ‖z * eigenvalue i‖ < 1) :
    ∃ w : ℂ,
      HasSum (fun j : ℕ => (∑ i, eigenvalue i ^ (j + 1)) * z ^ (j + 1) / ((j : ℂ) + 1)) w ∧
        Complex.exp w = (∏ i, (1 - z * eigenvalue i))⁻¹ := by
  let logarithms : ι → ℂ := fun i => -Complex.log (1 - z * eigenvalue i)
  have scalarSeries (i : ι) :
      HasSum (fun j : ℕ => (z * eigenvalue i) ^ (j + 1) / ((j : ℂ) + 1)) (logarithms i) :=
    Complex.hasSum_taylorSeries_neg_log' (insideDisk i)
  have factorsNonzero (i : ι) : 1 - z * eigenvalue i ≠ 0 := by
    intro factorZero
    have normOne : ‖z * eigenvalue i‖ = 1 := by rw [← sub_eq_zero.mp factorZero, norm_one]
    exact (ne_of_lt (insideDisk i)) normOne
  refine ⟨∑ i, logarithms i, ?_, ?_⟩
  · have total := hasSum_sum (s := Finset.univ) fun i _ => scalarSeries i
    convert total using 1
    funext j
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_comm (z ^ (j + 1))]
  · rw [Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show logarithms i = -Complex.log (1 - z * eigenvalue i) from rfl,
      Complex.exp_neg, Complex.exp_log (factorsNonzero i)]

-- project-zeros · P.M41335 · lines 32–87 · w377328 · adapted
theorem finiteOrderTraceLogGivesInverseDeterminant [FiniteDimensional ℂ W]
    (A : Module.End ℂ W) (period : ℕ) (periodPositive : 1 ≤ period)
    (returnsToIdentity : A ^ period = 1) {z : ℂ} (insideDisk : ‖z‖ < 1) :
    ∃ w : ℂ, HasSum (fun j : ℕ => LinearMap.trace ℂ W (A ^ (j + 1)) * z ^ (j + 1) / ((j : ℂ) + 1)) w ∧
      Complex.exp w = (LinearMap.det (1 - z • A))⁻¹ := by
  classical
  have periodNonzero := Nat.one_le_iff_ne_zero.mp periodPositive
  obtain ⟨index, basis, eigenvalue, actsDiagonally⟩ :=
    finiteOrderEigenbasis A period periodNonzero returnsToIdentity
  have : Finite index := Module.Finite.finite_basis basis
  let _ : Fintype index := Fintype.ofFinite index
  have powerAction (k : ℕ) (i : index) :
      (A ^ k) (basis i) = eigenvalue i ^ k • basis i :=
    powersOnEigenvector A (basis i) (eigenvalue i) (actsDiagonally i) k

  -- A^period fixes the eigenvectors, so each eigenvalue is a root of unity.
  have eigenvalueInsideDisk (i : index) : ‖z * eigenvalue i‖ < 1 := by
    have actsAsIdentity : eigenvalue i ^ period • basis i = (1 : ℂ) • basis i := calc
      _ = (A ^ period) (basis i) := (powerAction period i).symm
      _ = _ := by rw [returnsToIdentity, Module.End.one_apply, one_smul]
    have unitNorm : ‖eigenvalue i‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one
        (smul_left_injective ℂ (basis.ne_zero i) actsAsIdentity) periodNonzero
    simpa only [norm_mul, unitNorm, mul_one] using insideDisk

  -- Trace adds diagonal entries; determinant multiplies them.
  have traceOfPower (k : ℕ) : LinearMap.trace ℂ W (A ^ k) = ∑ i, eigenvalue i ^ k := by
    rw [LinearMap.trace_eq_matrix_trace ℂ basis,
      matrixInEigenbasisIsDiagonal basis _ _ (powerAction k), Matrix.trace_diagonal]
  have determinantFactors : LinearMap.det (1 - z • A) = ∏ i, (1 - z * eigenvalue i) := by
    have factorAction (i : index) : (1 - z • A) (basis i) = (1 - z * eigenvalue i) • basis i := by
      simp [actsDiagonally, sub_smul, smul_smul]
    rw [← LinearMap.det_toMatrix basis,
      matrixInEigenbasisIsDiagonal basis _ _ factorAction, Matrix.det_diagonal]
  simpa only [traceOfPower, determinantFactors] using
    sumScalarLogarithms eigenvalue z eigenvalueInsideDisk

end FiniteOrderTraceLogTeaching
