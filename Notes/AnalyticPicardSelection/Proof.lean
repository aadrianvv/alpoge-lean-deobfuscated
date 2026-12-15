import P.Hyperbolicity.P.PolynomialPicardOperator

/-!
# The polynomial Picard fixed point is analytic in its parameters

Differentiate the residual, not the chosen fixed-point map. The partial
derivative in the path variable is identity minus the Picard derivative.
The contraction bound makes it invertible, and uniqueness identifies the
implicit branch with the fixed point that was already selected.
-/

namespace AnalyticPicardSelectionTeaching

open Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

-- project-04 · P.M22560 · lines 12–17 · adapted
private theorem invertibleResidualDerivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (derivative : E →L[ℂ] E) (small : ‖derivative‖ < 1) :
    (1 - derivative).IsInvertible := by
  obtain ⟨inverseUnit, unitValue⟩ := IsUnit.one_sub_of_norm_lt_one small
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ((inverseUnit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) ?_ ?_
  · rw [← unitValue]
    exact inverseUnit.mul_inv
  · rw [← unitValue]
    exact inverseUnit.inv_mul

-- project-04 · P.M22560 · lines 26–61 · adapted
/-- Once an analytic operator locally determines a unique fixed point, the
selected fixed point agrees near the base parameter with the implicit branch. -/
private theorem analyticSelectedFixedPoint {Param Path : Type*}
    [NormedAddCommGroup Param] [NormedSpace ℂ Param] [CompleteSpace Param]
    [NormedAddCommGroup Path] [NormedSpace ℂ Path] [CompleteSpace Path]
    (operator : Param × Path → Path) (selected : Param → Path) (p₀ : Param) (radius : ℝ)
    (operatorAnalytic : AnalyticAt ℂ operator (p₀, selected p₀))
    (baseFixed : operator (p₀, selected p₀) = selected p₀)
    (baseInside : selected p₀ ∈ ball (0 : Path) radius)
    (contraction : LipschitzOnWith (1 / 2) (fun x => operator (p₀, x)) (ball 0 radius))
    (uniqueNear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ ball (0 : Path) radius,
      operator (p, x) = x → x = selected p) :
    AnalyticAt ℂ selected p₀ := by
  let x₀ := selected p₀
  let residual : Param × Path → Path := fun q => q.2 - operator q
  have residualSmooth : ContDiffAt ℂ ω residual (p₀, x₀) :=
    (analyticAt_snd.sub operatorAnalytic).contDiffAt
  have frozenDifferentiable : DifferentiableAt ℂ (fun x => operator (p₀, x)) x₀ :=
    (operatorAnalytic.comp
      (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun x => (p₀, x)) x₀)).differentiableAt
  -- Freeze the parameter, then compute the path derivative in two ways.
  have derivativeFromJoint : HasFDerivAt (fun x => residual (p₀, x))
      (fderiv ℂ residual (p₀, x₀) ∘L ContinuousLinearMap.inr ℂ Param Path) x₀ :=
    (residualSmooth.differentiableAt (by simp)).hasFDerivAt.comp x₀
      (hasFDerivAt_prodMk_right p₀ x₀)
  have derivativeFromResidual : HasFDerivAt (fun x => residual (p₀, x))
      (1 - fderiv ℂ (fun x => operator (p₀, x)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub frozenDifferentiable.hasFDerivAt
  have linearization : fderiv ℂ residual (p₀, x₀) ∘L ContinuousLinearMap.inr ℂ Param Path =
      1 - fderiv ℂ (fun x => operator (p₀, x)) x₀ :=
    derivativeFromJoint.unique derivativeFromResidual
  have derivativeSmall : ‖fderiv ℂ (fun x => operator (p₀, x)) x₀‖ < 1 := by
    have leHalf := norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds baseInside) contraction
    exact leHalf.trans_lt (by norm_num)
  have invertible :
      (fderiv ℂ residual (p₀, x₀) ∘L ContinuousLinearMap.inr ℂ Param Path).IsInvertible := by
    rw [linearization]
    exact invertibleResidualDerivative _ derivativeSmall
  have omegaNonzero : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let branch := residualSmooth.implicitFunction omegaNonzero invertible
  have branchSmooth : ContDiffAt ℂ ω branch p₀ :=
    residualSmooth.contDiffAt_implicitFunction omegaNonzero invertible
  have branchStartsAtFixedPoint : branch p₀ = x₀ :=
    residualSmooth.implicitFunction_apply_self omegaNonzero invertible
  have baseResidualZero : residual (p₀, x₀) = 0 := sub_eq_zero.2 baseFixed.symm
  have branchSolvesResidual : ∀ᶠ p in 𝓝 p₀, residual (p, branch p) = 0 := by
    simpa only [branch, baseResidualZero] using
      residualSmooth.eventually_apply_implicitFunction omegaNonzero invertible
  have branchStaysInside : ∀ᶠ p in 𝓝 p₀, branch p ∈ ball (0 : Path) radius :=
    branchSmooth.continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (by rw [branchStartsAtFixedPoint]; exact baseInside))
  have sameBranch : branch =ᶠ[𝓝 p₀] selected := by
    filter_upwards [branchSolvesResidual, branchStaysInside, uniqueNear] with p equation inside unique
    exact unique _ inside (sub_eq_zero.1 equation).symm
  exact branchSmooth.analyticAt.congr sameBranch

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Log2

variable {N R : ℕ}

-- project-04 · P.M22560 · lines 19–61 · adapted
/-- Analytic dependence of the fixed-point selection from the archived Picard contract. -/
theorem analyticAtSelectedPicardFixedPoint (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ)
    (X : ComplexVec N × ComplexVec R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : ComplexVec N) (c : ComplexVec R), ‖y‖ < T → ‖c‖ < ρ →
      PolynomialPicardOperator.picardOperator F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → PolynomialPicardOperator.picardOperator F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (PolynomialPicardOperator.picardOperator F (y, c)) (Metric.ball 0 (T + 1)))
    (y : ComplexVec N) (c : ComplexVec R) (hy : ‖y‖ < T) (hc : ‖c‖ < ρ) : AnalyticAt ℂ X (y, c) := by
  obtain ⟨fixed, inside, -, contraction⟩ := hX y c hy hc
  refine analyticSelectedFixedPoint (fun q => PolynomialPicardOperator.picardOperator F q.1 q.2)
    X (y, c) (T + 1)
    (PolynomialPicardOperator.analyticAt_picard_operator F ((y, c), X (y, c))) fixed
    (mem_ball_zero_iff.2 inside) contraction ?_
  have parametersStayInside : ∀ᶠ p in 𝓝 (y, c), ‖p.1‖ < T ∧ ‖p.2‖ < ρ :=
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hc)
  filter_upwards [parametersStayInside] with p hp x insideBall isFixed
  obtain ⟨-, -, uniqueness, -⟩ := hX p.1 p.2 hp.1 hp.2
  exact uniqueness x (mem_ball_zero_iff.1 insideBall).le isFixed

end

end AnalyticPicardSelectionTeaching
