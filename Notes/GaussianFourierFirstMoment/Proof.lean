module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real Gaussian and its first Fourier moment

Write the oscillatory Gaussian as an exponential of a quadratic. Its
derivative is a linear function times itself; integrating that derivative
relates the weighted integral to the unweighted one.
-/

namespace GaussianFourierFirstMomentTeaching

open Complex MeasureTheory

noncomputable section

-- project-zeros · P.M21635 · lines 7–17 · adapted
private def gaussianRate (y : ℝ) : ℂ := ((Real.pi * y : ℝ) : ℂ)

private def fourierSlope (b : ℝ) : ℂ := -2 * Real.pi * b * I

private def quadraticGaussian (a c : ℂ) (x : ℝ) : ℂ :=
  exp (-a * (x : ℂ) ^ 2 + c * x + 0)

private theorem gaussianRateRePositive (y : ℝ) (hy : 0 < y) : 0 < (gaussianRate y).re := by
  exact mul_pos Real.pi_pos hy

private theorem factorAsQuadratic (y b : ℝ) :
    (fun x : ℝ =>
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)) =
      quadraticGaussian (gaussianRate y) (fourierSlope b) := by
  funext x
  unfold quadraticGaussian gaussianRate fourierSlope
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- project-zeros · P.M21635 · lines 19–27 · adapted
theorem integrableGaussianPhase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ =>
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  rw [factorAsQuadratic]
  exact integrable_cexp_quadratic (gaussianRateRePositive y hy) _ _

-- project-zeros · P.M21635 · lines 29–50 · adapted
/-- Evaluate the known quadratic Gaussian formula at the Fourier parameters. -/
theorem integralGaussianPhase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  rw [factorAsQuadratic]
  have negativeRate : (-(gaussianRate y)).re < 0 := by
    rw [Complex.neg_re]
    exact neg_neg_of_pos (gaussianRateRePositive y hy)
  have yNonzero : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have prefactorBase : (Real.pi : ℂ) / - -(gaussianRate y) = ((y⁻¹ : ℝ) : ℂ) := by
    unfold gaussianRate
    push_cast
    field_simp
  have half : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have prefactor : ((Real.pi : ℂ) / - -(gaussianRate y)) ^ (1 / 2 : ℂ) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [prefactorBase, half, ← Complex.ofReal_cpow (inv_nonneg.2 hy.le)]
    congr 1
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  have exponent :
      (0 : ℂ) - (fourierSlope b) ^ 2 / (4 * -(gaussianRate y)) =
        -((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ) := by
    unfold fourierSlope gaussianRate
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf
  unfold quadraticGaussian
  rw [integral_cexp_quadratic negativeRate, prefactor, exponent]

-- project-zeros · P.M21635 · lines 83–95 · adapted
/-- A pure Fourier phase has modulus one, so the first moment has the
same integrability bound as the nonoscillatory first moment. -/
theorem integrableTimesGaussianPhase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ => (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have bareMoment := (integrable_mul_cexp_neg_mul_sq (gaussianRateRePositive y hy)).norm
  refine bareMoment.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have gaussianFactor :
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = exp (-gaussianRate y * (x : ℂ) ^ 2) := by
    unfold gaussianRate
    congr 1
    push_cast
    ring
  have phaseNorm : ‖exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)‖ = 1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (x * b)))
  rw [norm_mul, phaseNorm, mul_one, gaussianFactor]

-- project-zeros · P.M21635 · lines 70–81 · adapted
private theorem quadraticGaussianHasDerivative (a c : ℂ) (x : ℝ) :
    HasDerivAt (quadraticGaussian a c) ((-2 * a * x + c) * quadraticGaussian a c x) x := by
  have complexDerivative :
      HasDerivAt (fun z : ℂ => exp (-a * z ^ 2 + c * z + 0))
        ((-2 * a * x + c) * quadraticGaussian a c x) (x : ℂ) := by
    have chainRule := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp
    refine HasDerivAt.congr_deriv (f := fun z : ℂ => exp (-a * z ^ 2 + c * z + 0)) chainRule ?_
    simp only [quadraticGaussian, id, Pi.add_apply]
    push_cast
    ring_nf
  exact complexDerivative.comp_ofReal

-- project-zeros · P.M21635 · lines 113–137 · adapted
/-- The factor c/(2a) comes from integrating the derivative, before evaluating
any Gaussian integral. Integrability of both the Gaussian and its derivative
supplies the vanishing boundary terms through the whole-line FTC. -/
private theorem firstMomentFromDerivative {a c : ℂ} (ha : a ≠ 0)
    (baseIntegrable : Integrable (quadraticGaussian a c))
    (momentIntegrable : Integrable fun x : ℝ => (x : ℂ) * quadraticGaussian a c x) :
    (∫ x : ℝ, (x : ℂ) * quadraticGaussian a c x) =
      c / (2 * a) * (∫ x : ℝ, quadraticGaussian a c x) := by
  have splitDerivative :
      (fun x : ℝ => (-2 * a * x + c) * quadraticGaussian a c x) =
        fun x : ℝ => (-2 * a) * ((x : ℂ) * quadraticGaussian a c x) +
          c * quadraticGaussian a c x := by
    funext x
    ring
  have derivativeIntegrable : Integrable (fun x : ℝ => (-2 * a * x + c) * quadraticGaussian a c x) := by
    rw [splitDerivative]
    exact (momentIntegrable.const_mul _).add (baseIntegrable.const_mul _)
  have totalDerivative := integral_eq_zero_of_hasDerivAt_of_integrable
    (quadraticGaussianHasDerivative a c) derivativeIntegrable baseIntegrable
  rw [splitDerivative, integral_add (momentIntegrable.const_mul _) (baseIntegrable.const_mul _),
    integral_const_mul, integral_const_mul] at totalDerivative
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero ha)]
  linear_combination (-1 : ℂ) * totalDerivative

-- project-zeros · P.M21635 · lines 97–146 · adapted
theorem integralTimesGaussianPhase (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      -I * ((y ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  have asMoment :
      (fun x : ℝ => (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)) =
        fun x : ℝ => (x : ℂ) * quadraticGaussian (gaussianRate y) (fourierSlope b) x := by
    funext x
    rw [mul_assoc]
    exact congrArg ((x : ℂ) * ·) (congrFun (factorAsQuadratic y b) x)
  have momentIntegrable := integrableTimesGaussianPhase y hy b
  rw [asMoment] at momentIntegrable
  have baseIntegrable := integrableGaussianPhase y hy b
  have baseValue := integralGaussianPhase y hy b
  rw [factorAsQuadratic y b] at baseIntegrable baseValue
  have rateNonzero : gaussianRate y ≠ 0 := by
    intro h
    simpa [h] using gaussianRateRePositive y hy
  rw [asMoment, firstMomentFromDerivative rateNonzero baseIntegrable momentIntegrable, baseValue]
  have yNonzero : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have piNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ratio : fourierSlope b / (2 * gaussianRate y) = -I * (b : ℂ) * ((y⁻¹ : ℝ) : ℂ) := by
    unfold fourierSlope gaussianRate
    push_cast
    field_simp
  have amplitude : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [ratio, amplitude]
  push_cast
  ring

end

end GaussianFourierFirstMomentTeaching
