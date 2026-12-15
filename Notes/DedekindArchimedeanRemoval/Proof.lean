import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
Remove the discriminant and archimedean factors of completed Dedekind zeta.
The reciprocal gamma factors are entire even though the gamma factors have
poles. Positive field degree guarantees that the inverse factor vanishes at
the origin. On the open right half-plane it creates no zeros.

Source: project-zeros, P.M33739:19–60. This passage gives no zero-free
region for Dedekind zeta itself.
-/

set_option autoImplicit false

namespace DedekindArchimedeanRemoval

open Complex NumberField NumberField.InfinitePlace

noncomputable section

variable (K : Type) [Field K] [NumberField K]

-- project-zeros · P.M33739 · lines 19–21 · w315215 · adapted
theorem absoluteDiscriminantNonzero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  have realDiscriminantNonzero : (discr K : ℝ) ≠ 0 := by
    exact_mod_cast discr_ne_zero K
  exact ofReal_ne_zero.mpr (abs_ne_zero.mpr realDiscriminantNonzero)

-- project-zeros · P.M33739 · lines 23–25 · w470266
/-- Multiply by this factor to cancel the discriminant power and the two gamma powers. -/
def inverseArchimedeanFactor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

-- project-zeros · P.M33739 · lines 27–35 · w989352 · adapted
theorem inverseArchimedeanFactorEntire :
    Differentiable ℂ (inverseArchimedeanFactor K) := by
  have exponentEntire : Differentiable ℂ (fun s : ℂ => -(s / 2)) :=
    (differentiable_id.div_const (2 : ℂ)).neg
  have discriminantPowerEntire : Differentiable ℂ
      (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) :=
    fun s => (exponentEntire s).const_cpow (Or.inl (absoluteDiscriminantNonzero K))
  -- Use the entire reciprocal functions directly, not differentiability of Γ at its poles.
  exact (discriminantPowerEntire.mul
    (differentiable_Gammaℝ_inv.pow (nrRealPlaces K))).mul
      (differentiable_Gammaℂ_inv.pow (nrComplexPlaces K))

private theorem atLeastOneArchimedeanPlace :
    0 < nrRealPlaces K ∨ 0 < nrComplexPlaces K := by
  have signatureCountsDegree := card_add_two_mul_card_eq_rank K
  have positiveDegree : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

-- project-zeros · P.M33739 · lines 37–47 · w180505 · adapted
/-- Positive field degree ensures at least one vanishing reciprocal factor occurs. -/
theorem inverseArchimedeanFactorAtOrigin : inverseArchimedeanFactor K 0 = 0 := by
  -- In Mathlib the gamma functions are totalized at the origin.
  have realGammaAtOrigin : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have complexGammaAtOrigin : Gammaℂ 0 = 0 := by
    simp [Gammaℂ_def, Gamma_zero]
  rw [inverseArchimedeanFactor, realGammaAtOrigin, complexGammaAtOrigin, inv_zero]
  rcases atLeastOneArchimedeanPlace K with realPlace | complexPlace
  · simp [zero_pow realPlace.ne']
  · simp [zero_pow complexPlace.ne']

-- project-zeros · P.M33739 · lines 49–52 · w688789 · adapted
/-- The complex gamma factor splits into two real gamma factors, both evaluated in the right half-plane. -/
theorem complexGammaFactorNonzero {s : ℂ} (rightHalfPlane : 0 < s.re) :
    Gammaℂ s ≠ 0 := by
  have shiftedRealPart : 0 < (s + 1).re := by
    rw [add_re, one_re]
    exact add_pos rightHalfPlane zero_lt_one
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos rightHalfPlane)
    (Gammaℝ_ne_zero_of_re_pos shiftedRealPart)

-- project-zeros · P.M33739 · lines 54–60 · w271190 · adapted
theorem inverseArchimedeanFactorNonzero {s : ℂ} (rightHalfPlane : 0 < s.re) :
    inverseArchimedeanFactor K s ≠ 0 := by
  have discriminantPowerNonzero : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    intro powerZero
    rw [cpow_eq_zero_iff] at powerZero
    exact absoluteDiscriminantNonzero K powerZero.1
  have realGammaPowerNonzero : (Gammaℝ s)⁻¹ ^ nrRealPlaces K ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos rightHalfPlane))
  have complexGammaPowerNonzero : (Gammaℂ s)⁻¹ ^ nrComplexPlaces K ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (complexGammaFactorNonzero rightHalfPlane))
  exact mul_ne_zero (mul_ne_zero discriminantPowerNonzero realGammaPowerNonzero)
    complexGammaPowerNonzero

end
end DedekindArchimedeanRemoval
