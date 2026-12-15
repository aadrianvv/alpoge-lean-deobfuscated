import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices

/-!
Project-zilber-pink P.M73942:20–71. Conjugate from a positive metric
to the Euclidean metric, then evaluate functions on the finite real
spectrum. The original bundle type is retained.
-/

namespace PositiveMetricSpectralCalculusTeaching

open Matrix Finset
open PureShimura2.L (RestIndex)

noncomputable section

variable {n : ℕ} {Q T : Matrix (Fin n) (Fin n) ℝ}

-- project-zilber-pink · P.M73942 · lines 20–38 · w450089 · adapted
open scoped MatrixOrder in
theorem diagonalizeInPositiveMetric (metricPositive : Q.PosDef)
    (selfAdjointInMetric : Tᵀ * Q = Q * T) :
    ∃ (forward backward : Matrix (Fin n) (Fin n) ℝ) (eigenvalue : Fin n → ℝ),
      forward * backward = 1 ∧ Q = backwardᵀ * backward ∧
        T = forward * diagonal eigenvalue * backward := by
  obtain ⟨root, rootSymmetric, rfl⟩ :
      ∃ root : Matrix (Fin n) (Fin n) ℝ, rootᵀ = root ∧ root * root = Q :=
    ⟨CFC.sqrt Q, (CFC.sqrt_nonneg Q).posSemidef.1,
      CFC.sqrt_mul_sqrt_self Q metricPositive.posSemidef.nonneg⟩
  obtain ⟨rootInverse, rootTimesInverse⟩ :=
    (isUnit_of_mul_isUnit_left metricPositive.isUnit).exists_right_inv
  have inverseTimesRoot := mul_eq_one_comm.mp rootTimesInverse
  have transposeInverseTimesRoot : rootInverseᵀ * root = 1 := by
    rw [← rootSymmetric, ← transpose_mul, rootTimesInverse, transpose_one]

  -- In Euclidean coordinates, the weighted symmetry becomes ordinary symmetry.
  have conjugateHermitian : (root * T * rootInverse).IsHermitian := by
    change (root * T * rootInverse)ᵀ = root * T * rootInverse
    rw [transpose_mul, transpose_mul, rootSymmetric]
    calc
      rootInverseᵀ * (Tᵀ * root) =
          rootInverseᵀ * (Tᵀ * (root * root)) * rootInverse := by
        simp only [mul_assoc, rootTimesInverse, mul_one]
      _ = rootInverseᵀ * ((root * root) * T) * rootInverse := by
        rw [selfAdjointInMetric]
      _ = (rootInverseᵀ * root) * (root * T) * rootInverse := by
        noncomm_ring
      _ = root * T * rootInverse := by rw [transposeInverseTimesRoot, one_mul]

  obtain ⟨orthogonal, eigenvalue, inverseByTranspose, spectralForm⟩ :
      ∃ (orthogonal : Matrix (Fin n) (Fin n) ℝ) (eigenvalue : Fin n → ℝ),
        orthogonal * orthogonalᵀ = 1 ∧
          root * T * rootInverse = orthogonal * diagonal eigenvalue * orthogonalᵀ :=
    ⟨conjugateHermitian.eigenvectorUnitary, conjugateHermitian.eigenvalues,
      conjugateHermitian.eigenvectorUnitary.2.2, conjugateHermitian.spectral_theorem⟩
  refine ⟨rootInverse * orthogonal, orthogonalᵀ * root, eigenvalue, ?_, ?_, ?_⟩
  · calc
      _ = rootInverse * (orthogonal * orthogonalᵀ) * root := by noncomm_ring
      _ = 1 := by rw [inverseByTranspose, mul_one, inverseTimesRoot]
  · rw [transpose_mul, transpose_transpose, rootSymmetric]
    calc
      root * root = root * (orthogonal * orthogonalᵀ) * root := by
        rw [inverseByTranspose, mul_one]
      _ = _ := by noncomm_ring
  · calc
      T = (rootInverse * root) * T * (rootInverse * root) := by
        rw [inverseTimesRoot, one_mul, mul_one]
      _ = rootInverse * (root * T * rootInverse) * root := by noncomm_ring
      _ = _ := by rw [spectralForm]; noncomm_ring

-- project-zilber-pink · P.M73942 · lines 40–71 · w240553 · adapted
theorem functionalCalculusInPositiveMetric (metricPositive : Q.PosDef)
    (selfAdjointInMetric : Tᵀ * Q = Q * T) : Nonempty (RestIndex Q T) := by
  obtain ⟨forward, backward, eigenvalue, forwardBackward, rfl, rfl⟩ :=
    diagonalizeInPositiveMetric metricPositive selfAdjointInMetric
  have backwardForward := mul_eq_one_comm.mp forwardBackward
  let applyOnSpectrum (f : ℝ → ℝ) :=
    forward * diagonal (f ∘ eigenvalue) * backward
  have evaluatesOne : applyOnSpectrum (1 : ℝ → ℝ) = 1 := by
    change forward * 1 * backward = 1
    rw [mul_one, forwardBackward]
  have evaluatesProduct (f g : ℝ → ℝ) :
      applyOnSpectrum (f * g) = applyOnSpectrum f * applyOnSpectrum g := by
    change forward * diagonal (fun i => (f ∘ eigenvalue) i * (g ∘ eigenvalue) i) * backward =
      (forward * diagonal (f ∘ eigenvalue) * backward) *
        (forward * diagonal (g ∘ eigenvalue) * backward)
    rw [← diagonal_mul_diagonal]
    calc
      _ = forward * diagonal (f ∘ eigenvalue) * (backward * forward) *
          diagonal (g ∘ eigenvalue) * backward := by rw [backwardForward, mul_one]; noncomm_ring
      _ = _ := by noncomm_ring
  let calculus : (ℝ → ℝ) →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    AlgHom.ofLinearMap
      (LinearMap.mulLeftRight ℝ (forward, backward) ∘ₗ diagonalLinearMap _ ℝ ℝ ∘ₗ
        LinearMap.funLeft ℝ ℝ eigenvalue)
      evaluatesOne evaluatesProduct

  -- Multiplying by the metric turns conjugation into congruence, preserving positivity.
  have metricTimesCalculus (f : ℝ → ℝ) :
      backwardᵀ * backward * calculus f = backwardᵀ * diagonal (f ∘ eigenvalue) * backward := by
    change (backwardᵀ * backward) * (forward * diagonal (f ∘ eigenvalue) * backward) = _
    calc
      _ = backwardᵀ * (backward * forward) * diagonal (f ∘ eigenvalue) * backward := by
        noncomm_ring
      _ = _ := by rw [backwardForward, mul_one]
  let spectrum := univ.image eigenvalue
  have belongsToSpectrum (i : Fin n) : eigenvalue i ∈ spectrum :=
    mem_image_of_mem eigenvalue (mem_univ i)
  refine ⟨{
    F := calculus
    s := spectrum
    id := rfl
    ext := ?_
    norm_charpoly_root_le := ?_
    pos := ?_
    sym := ?_
    exp := ?_
    tr := ?_ }⟩
  · intro f g agree
    have sameDiagonal : f ∘ eigenvalue = g ∘ eigenvalue :=
      funext fun i => agree _ (belongsToSpectrum i)
    exact congrArg (fun values => forward * diagonal values * backward) sameDiagonal
  · intro value belongs
    obtain ⟨i, -, rfl⟩ := mem_image.mp belongs
    let coordinate : Fin n → ℝ := Pi.single i (1 : ℝ)
    have returnsCoordinate : backward *ᵥ forward *ᵥ coordinate = coordinate := by
      rw [mulVec_mulVec, backwardForward, one_mulVec]
    refine ⟨forward *ᵥ coordinate, ?_, ?_⟩
    · intro isZero
      rw [isZero, mulVec_zero] at returnsCoordinate
      simpa [coordinate] using congrFun returnsCoordinate i
    · rw [← mulVec_mulVec, ← mulVec_mulVec, returnsCoordinate]
      dsimp only [coordinate]
      rw [diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul]
  · intro f positiveOnSpectrum
    rw [metricTimesCalculus]
    have positiveDiagonal : (diagonal (f ∘ eigenvalue)).PosDef :=
      PosDef.diagonal fun i => positiveOnSpectrum _ (belongsToSpectrum i)
    exact positiveDiagonal.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr (IsUnit.of_mul_eq_one _ backwardForward))
  · intro f
    have transposeIdentity := congrArg transpose (metricTimesCalculus f)
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at transposeIdentity
    rw [transposeIdentity, metricTimesCalculus, mul_assoc]
  · intro f
    change NormedSpace.exp (applyOnSpectrum f) = applyOnSpectrum (Real.exp ∘ f)
    unfold applyOnSpectrum
    rw [← inv_eq_right_inv forwardBackward,
      Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ forwardBackward),
      exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
    rfl
  · intro f nonnegativeOnSpectrum
    change 0 ≤ (applyOnSpectrum f).trace
    unfold applyOnSpectrum
    rw [trace_mul_cycle, backwardForward, one_mul, trace_diagonal]
    exact sum_nonneg fun i _ => nonnegativeOnSpectrum _ (belongsToSpectrum i)

end
end PositiveMetricSpectralCalculusTeaching
