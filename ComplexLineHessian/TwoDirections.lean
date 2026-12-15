import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Test the quadratic lower bound on both real axes of the complex line.
The real part of a holomorphic function has opposite second derivatives on
those axes, so adding the two inequalities removes that term.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open Complex (I)
open scoped ContDiff

namespace ComplexLineHessian

private def SecondDerivativeAtZero (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ f', (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ HasDerivAt f' a 0

private theorem secondDerivativeSub {f g : ℝ → ℝ} {a b : ℝ}
    (hf : SecondDerivativeAtZero f a) (hg : SecondDerivativeAtZero g b) :
    SecondDerivativeAtZero (f - g) (a - b) := by
  obtain ⟨f', df, ddf⟩ := hf
  obtain ⟨g', dg, ddg⟩ := hg
  exact ⟨f' - g', (df.and dg).mono fun _ d => d.1.sub d.2, ddf.sub ddg⟩

private theorem secondDerivativeNonnegative {f : ℝ → ℝ} {a : ℝ}
    (hf : SecondDerivativeAtZero f a) (minimum : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨f', df, ddf⟩ := hf
  have second : deriv (deriv f) 0 = a :=
    (EventuallyEq.deriv_eq (df.mono fun _ d => d.deriv)).trans ddf.deriv
  by_contra negative
  have maximum := isLocalMax_of_deriv_deriv_neg
    (second.trans_lt (not_le.mp negative)) minimum.deriv_eq_zero df.self_of_nhds.continuousAt
  have constant : f =ᶠ[𝓝 0] fun _ => f 0 :=
    (maximum.and minimum).mono fun _ h => le_antisymm h.1 h.2
  rw [constant.deriv.deriv_eq] at second
  simp at second
  exact negative second.le

private theorem quadraticSecondDerivative (κ : ℝ) :
    SecondDerivativeAtZero (fun t => κ * t ^ 2) (2 * κ) := by
  rw [mul_comm 2 κ]
  exact ⟨fun t => κ * (2 * t),
    Eventually.of_forall fun t => by simpa using (hasDerivAt_pow 2 t).const_mul κ,
    by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul κ⟩

private theorem realRayTendsToZero (a : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ) * a) (𝓝 0) (𝓝 0) :=
  (Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)

private theorem derivOfRealPartOnRay {h : ℂ → ℂ} {a : ℂ} (b : ℂ) {t : ℝ}
    (d : DifferentiableAt ℂ h ((t : ℂ) * a)) :
    HasDerivAt (fun t : ℝ => (h (t * a) * b).re) (deriv h (t * a) * a * b).re t :=
  ((HasDerivAt.comp (t : ℂ) (h₂ := h) (h := fun s => s * a) d.hasDerivAt
    (hasDerivAt_mul_const a)).mul_const b).real_of_complex

private theorem holomorphicSecondOnRay {h : ℂ → ℂ} (analytic : AnalyticAt ℂ h 0) (a : ℂ) :
    SecondDerivativeAtZero (fun t : ℝ => (h (t * a)).re) (deriv (deriv h) 0 * a * a).re := by
  refine ⟨fun t => (deriv h (t * a) * a).re,
    ((realRayTendsToZero a).eventually analytic.eventually_analyticAt).mono fun t ht => ?_, ?_⟩
  · simpa only [mul_one] using derivOfRealPartOnRay 1 ht.differentiableAt
  · have second := derivOfRealPartOnRay (h := deriv h) (a := a) a (t := 0)
      (by simpa using analytic.deriv.differentiableAt)
    rwa [Complex.ofReal_zero, zero_mul] at second

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem finiteOrderLeSmooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

private theorem hessianOnRealLine {ψ : E → ℝ} (smooth : ContDiff ℝ ∞ ψ) (y u : E) :
    SecondDerivativeAtZero (fun t : ℝ => ψ (y + t • u))
      (fderiv ℝ (fderiv ℝ ψ) y u u) := by
  have line (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add y
  refine ⟨fun t => fderiv ℝ ψ (y + t • u) u, Eventually.of_forall fun t =>
    (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line t), ?_⟩
  have smoothDerivative : ContDiff ℝ 1 (fderiv ℝ ψ) :=
    smooth.fderiv_right (m := 1) (finiteOrderLeSmooth 2)
  have second := ((smoothDerivative.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    (line 0)).clm_apply (hasDerivAt_const 0 u)
  simpa using second

private theorem dropCubicRemainder {ψ : E → ℝ} (y v : E) {h : ℂ → ℂ}
    {κ κ' C : ℝ} (below : κ' < κ)
    (bound : ∀ᶠ s : ℂ in 𝓝 0,
      ψ y - (h 0).re + κ * ‖s‖ ^ 2 - C * ‖s‖ ^ 3 ≤ ψ (y + s • v) - (h s).re) :
    ∀ᶠ s : ℂ in 𝓝 0, ψ y - (h 0).re + κ' * ‖s‖ ^ 2 ≤ ψ (y + s • v) - (h s).re := by
  have tendsZero : Tendsto (fun s : ℂ => C * ‖s‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
  filter_upwards [bound, tendsZero.eventually (eventually_lt_nhds (sub_pos.mpr below))]
    with s original small
  have loss : C * ‖s‖ ^ 3 ≤ (κ - κ') * ‖s‖ ^ 2 := by
    calc
      C * ‖s‖ ^ 3 = (C * ‖s‖) * ‖s‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small.le (sq_nonneg _)
  linarith

private theorem compareOneDirection {ψ : E → ℝ} (smooth : ContDiff ℝ ∞ ψ)
    (y v : E) {h : ℂ → ℂ} (analytic : AnalyticAt ℂ h 0) (a : ℂ) (unitNorm : ‖a‖ = 1)
    {κ : ℝ} (bound :
      ∀ᶠ s : ℂ in 𝓝 0, ψ y - (h 0).re + κ * ‖s‖ ^ 2 ≤ ψ (y + s • v) - (h s).re) :
    2 * κ ≤ fderiv ℝ (fderiv ℝ ψ) y (a • v) (a • v) - (deriv (deriv h) 0 * a * a).re := by
  have minimum : IsLocalMin
      (fun t : ℝ => ψ (y + t • (a • v)) - (h (t * a)).re - κ * t ^ 2) 0 := by
    filter_upwards [(realRayTendsToZero a).eventually bound] with t onRay
    rw [mul_smul, Complex.coe_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      unitNorm, mul_one, sq_abs] at onRay
    simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    linarith
  have second := secondDerivativeSub
    (secondDerivativeSub (hessianOnRealLine smooth y (a • v)) (holomorphicSecondOnRay analytic a))
    (quadraticSecondDerivative κ)
  have nonnegative := secondDerivativeNonnegative second minimum
  linarith

/-- The two real axes remove the holomorphic contribution and leave the Hessian trace divided by four. -/
theorem quadraticGrowthLeHessianTrace {ψ : E → ℝ} (smooth : ContDiff ℝ ∞ ψ)
    (y v : E) {h : ℂ → ℂ} (analytic : AnalyticAt ℂ h 0) {κ C : ℝ}
    (bound : ∀ᶠ s : ℂ in 𝓝 0,
      ψ y - (h 0).re + κ * ‖s‖ ^ 2 - C * ‖s‖ ^ 3 ≤ ψ (y + s • v) - (h s).re) :
    κ ≤ (fderiv ℝ (fderiv ℝ ψ) y v v + fderiv ℝ (fderiv ℝ ψ) y (I • v) (I • v)) / 4 := by
  refine le_of_forall_lt_imp_le_of_dense fun κ' below => ?_
  have quadraticBound := dropCubicRemainder y v below bound
  have realAxis := compareOneDirection smooth y v analytic 1 (by simp) quadraticBound
  have imaginaryAxis := compareOneDirection smooth y v analytic I Complex.norm_I quadraticBound
  simp only [one_smul, mul_one] at realAxis
  rw [mul_assoc _ I, Complex.I_mul_I, mul_neg_one, Complex.neg_re] at imaginaryAxis
  -- In the sum the holomorphic terms have opposite signs; the two left sides give 4κ'.
  linarith

end ComplexLineHessian
