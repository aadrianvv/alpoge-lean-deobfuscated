module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Project-zeros P.M51098. Put the complex Fourier phase in the real
inner-product convention of the Gaussian integral. Then the real
dimension and the two scalar coefficients give the explicit formula.
-/

namespace ComplexGaussianFourierTeaching

open Complex MeasureTheory
open scoped RealInnerProductSpace

-- project-zeros · P.M51098 · lines 9–21 · adapted
/-- The bilinear phase z*b pairs z with the conjugate of b. -/
private theorem phaseAsRealInnerProduct (y : ℝ) (b : ℂ) :
    (fun z : ℂ => exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I)) =
    fun z : ℂ => exp (-((2 * Real.pi * y : ℝ) : ℂ) * ‖z‖ ^ 2 +
      (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ)) := by
  funext z
  have realPairing : (⟪(starRingEnd ℂ) b, z⟫ : ℝ) = (z * b).re := by
    rw [Complex.inner]
    simp [mul_comm]
  have radialExponent :
      -((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ) =
        -((2 * Real.pi * y : ℝ) : ℂ) * ‖z‖ ^ 2 := by
    push_cast
    ring
  have phaseExponent :
      -((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I =
        (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ) := by
    rw [realPairing]
    push_cast
    ring
  rw [← Complex.exp_add, radialExponent, phaseExponent]

-- project-zeros · P.M51098 · lines 23–24 · adapted
private theorem widthHasPositiveRealPart (y : ℝ) (hy : 0 < y) :
    0 < (((2 * Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]
  positivity

-- project-zeros · P.M51098 · lines 26–30 · w876079 · adapted
theorem gaussianWithBilinearPhaseIntegrable (y : ℝ) (hy : 0 < y) (b : ℂ) :
    Integrable fun z : ℂ => exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) := by
  rw [phaseAsRealInnerProduct]
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (widthHasPositiveRealPart y hy)
    (-4 * Real.pi * I) ((starRingEnd ℂ) b)

-- project-zeros · P.M51098 · lines 32–50 · w720285 · adapted
theorem integralGaussianWithBilinearPhase (y : ℝ) (hy : 0 < y) (b : ℂ) :
    ∫ z : ℂ, exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ)) := by
  have yNonzero : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

  -- In real dimension two, the prefactor is π divided by the Gaussian width.
  have normalizePrefactor :
      (Real.pi : ℂ) / (((2 * Real.pi * y : ℝ) : ℂ)) = (((2 * y)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp [piNonzero, yNonzero]
  have frequencySquared : (-4 * (Real.pi : ℂ) * I) ^ 2 = -16 * (Real.pi : ℂ) ^ 2 := calc
    _ = 16 * (Real.pi : ℂ) ^ 2 * I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring
  have normalizeExponent :
      (-4 * (Real.pi : ℂ) * I) ^ 2 * (‖(starRingEnd ℂ) b‖ : ℂ) ^ 2 /
          (4 * (((2 * Real.pi * y : ℝ) : ℂ))) =
        -((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.norm_conj, frequencySquared]
    push_cast
    field_simp [piNonzero, yNonzero]
    ring
  have halfDimension : (((2 : ℕ) : ℂ) / 2) = 1 := by norm_num
  have integralInRealPairing :=
    congrArg (fun kernel : ℂ → ℂ => ∫ z, kernel z) (phaseAsRealInnerProduct y b)
  rw [integralInRealPairing, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
      (widthHasPositiveRealPart y hy), Complex.finrank_real_complex, halfDimension,
    Complex.cpow_one, normalizePrefactor, normalizeExponent]

end ComplexGaussianFourierTeaching
