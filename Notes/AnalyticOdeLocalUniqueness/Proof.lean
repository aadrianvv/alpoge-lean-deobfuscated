module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Project-zeros P.M43013. A nonzero analytic germ has a finite order of
vanishing. The linear ODE rules out a positive order by comparing its
leading term on the punctured neighborhood.
-/

namespace AnalyticOdeLocalUniquenessTeaching

open Filter Topology

-- project-zeros · P.M43013 · lines 23–37 · adapted
/-- Divide the differentiated factorization by the common nonzero power. -/
private theorem puncturedLeadingTerm {f V g : ℂ → ℂ} {ρ : ℂ} {m : ℕ}
    (factorization : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z)
    (factorAnalytic : AnalyticAt ℂ g ρ)
    (odeNearCenter : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝[≠] ρ,
      ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z) = 0 := by
  filter_upwards [nhdsWithin_le_nhds factorization.deriv,
    nhdsWithin_le_nhds odeNearCenter, nhdsWithin_le_nhds factorization,
    nhdsWithin_le_nhds factorAnalytic.eventually_analyticAt, self_mem_nhdsWithin]
    with z derivativeMatches odeHere factorizationHere analyticHere awayFromCenter
  have derivativeOfProduct :=
    ((((hasDerivAt_id' z).sub_const ρ).pow (m + 1)).mul
      analyticHere.differentiableAt.hasDerivAt).deriv
  simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply] at derivativeOfProduct
  push_cast at derivativeOfProduct
  have differentiatedFactorization :
      deriv f z = ((m : ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z :=
    derivativeMatches.trans derivativeOfProduct
  have odeWithFactor : deriv f z = -(V z * ((z - ρ) ^ (m + 1) * g z)) := by
    rw [odeHere, factorizationHere]
  have displacementNonzero : z - ρ ≠ 0 := sub_ne_zero.mpr awayFromCenter
  apply mul_left_cancel₀ (pow_ne_zero m displacementNonzero)
  calc
    _ = (((m : ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z) +
          V z * ((z - ρ) ^ (m + 1) * g z) := by
        rw [pow_succ]
        ring
    _ = _ := by
      rw [← differentiatedFactorization, odeWithFactor, neg_add_cancel, mul_zero]

-- project-zeros · P.M43013 · lines 11–47 · w451543 · adapted
theorem analyticSolutionZeroNearItsZero {f V : ℂ → ℂ} {ρ : ℂ}
    (analyticAtCenter : AnalyticAt ℂ f ρ) (coefficientContinuous : ContinuousAt V ρ)
    (zeroAtCenter : f ρ = 0) (odeNearCenter : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝 ρ, f z = 0 := by
  by_contra notLocallyZero
  obtain ⟨order, factor, factorAnalytic, factorNonzero, factorization⟩ :=
    analyticAtCenter.exists_eventuallyEq_pow_smul_nonzero_iff.mpr notLocallyZero
  cases order with
  | zero =>
    have centerValue : f ρ = factor ρ := by
      simpa only [pow_zero, one_smul] using factorization.self_of_nhds
    exact factorNonzero (centerValue ▸ zeroAtCenter)
  | succ m =>
    have factorizationByProduct : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * factor z :=
      factorization.mono fun z equal => by rw [equal, smul_eq_mul]
    let residual (z : ℂ) :=
      ((m : ℂ) + 1) * factor z + (z - ρ) * (deriv factor z + V z * factor z)
    have zeroAwayFromCenter : ∀ᶠ z in 𝓝[≠] ρ, residual z = 0 :=
      puncturedLeadingTerm factorizationByProduct factorAnalytic odeNearCenter
    have continuousAtCenter : ContinuousAt residual ρ :=
      (continuousAt_const.mul factorAnalytic.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul
          (factorAnalytic.deriv.continuousAt.add
            (coefficientContinuous.mul factorAnalytic.continuousAt)))
    have residualTendsToValue : Tendsto residual (𝓝[≠] ρ) (𝓝 (residual ρ)) :=
      continuousAtCenter.tendsto.mono_left nhdsWithin_le_nhds
    have residualTendsToZero : Tendsto residual (𝓝[≠] ρ) (𝓝 0) :=
      tendsto_const_nhds.congr' (zeroAwayFromCenter.mono fun z equal => equal.symm)
    have residualAtCenterIsZero := tendsto_nhds_unique residualTendsToValue residualTendsToZero
    have leadingTermIsZero : ((m : ℂ) + 1) * factor ρ = 0 := by
      simpa only [residual, sub_self, zero_mul, add_zero] using residualAtCenterIsZero
    exact (mul_ne_zero (Nat.cast_add_one_ne_zero m) factorNonzero) leadingTermIsZero

end AnalyticOdeLocalUniquenessTeaching
