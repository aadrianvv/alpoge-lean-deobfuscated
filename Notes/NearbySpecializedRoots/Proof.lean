import P.Hyperbolicity.M.MonicRootLocationBounds
import P.Hyperbolicity.N.NonzeroPolynomialNearPoint
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Algebra.MvPolynomial

/-!
Project 04, P.M21594:47–77. Specialize one monic minimal polynomial at
nearby base parameters, then find a root near the given value while
avoiding the zero set of the base divisor.
-/

set_option autoImplicit false

open Filter Topology Polynomial
open ArithmeticCore.Hyperbolic2.ComplexPointApproximation

namespace NearbySpecializedRoots

universe u v

variable {k : Type u} {A : Type v} [Field k] [Algebra k ℂ] [CommRing A] [domainA : IsDomain A]
  [Algebra k A] {s : ℕ} [Algebra (MvPolynomial (Fin s) k) A]
  [IsScalarTower k (MvPolynomial (Fin s) k) A]

-- Project 04 · P.M21594 · lines 18–19
/-- Evaluate the coefficients of a polynomial over the base at a complex point. -/
noncomputable abbrev coefficientsAt (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

-- Project 04 · P.M21594 · lines 57–59 · adapted
/-- At a fixed proposed root, varying the coefficients is evaluation of one
multivariate polynomial: put the proposed root into each term once. -/
private theorem continuousResidual (Q : (MvPolynomial (Fin s) k)[X]) (x : ℂ) :
    Continuous fun y : Fin s → ℂ => (Q.map (coefficientsAt y)).eval x := by
  let residual : MvPolynomial (Fin s) ℂ :=
    Q.sum fun j a => MvPolynomial.map (algebraMap k ℂ) a * MvPolynomial.C (x ^ j)
  have evaluateResidual (y : Fin s → ℂ) :
      (Q.map (coefficientsAt y)).eval x = MvPolynomial.eval y residual := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, residual, Polynomial.sum,
      map_sum, map_mul, MvPolynomial.eval_C, coefficientsAt, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval_map]
  simpa only [evaluateResidual] using MvPolynomial.continuous_eval residual

-- Project 04 · P.M21594 · lines 47–76 · local assertion w424931 · adapted
set_option linter.unusedSectionVars false in
include domainA in
/-- For each requested radius, find a base point off the divisor and a nearby
root of the specialized monic minimal polynomial. This does not lift the root. -/
theorem existsBaseAndRootNear [IsDomain (MvPolynomial (Fin s) k)]
    [IsIntegrallyClosed (MvPolynomial (Fin s) k)] [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (z : A →ₐ[k] ℂ) (u : A) (N : MvPolynomial (Fin s) k) (nonzero : N ≠ 0) :
    let c : Fin s → ℂ := fun i =>
      z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))
    let Q := minpoly (MvPolynomial (Fin s) k) u
    ∀ m : ℕ, ∃ y : Fin s → ℂ, ∃ r : ℂ, dist y c < 1 / (m + 1) ∧
      MvPolynomial.eval y (N.map (algebraMap k ℂ)) ≠ 0 ∧
      (Q.map (coefficientsAt y)).IsRoot r ∧ dist r (z u) < 1 / (m + 1) := by
  intro c Q
  let restrictZ := z.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) A)
  have specializationAtCenter : coefficientsAt c = restrictZ.toRingHom :=
    (congrArg AlgHom.toRingHom (MvPolynomial.aeval_unique restrictZ)).symm
  have residualAtCenter : (Q.map (coefficientsAt c)).eval (z u) = 0 := by
    calc
      (Q.map (coefficientsAt c)).eval (z u) =
          ((Q.map (algebraMap (MvPolynomial (Fin s) k) A)).map (z : A →+* ℂ)).eval (z u) := by
        rw [Polynomial.map_map, specializationAtCenter]
        rfl
      _ = z ((Q.map (algebraMap (MvPolynomial (Fin s) k) A)).eval u) :=
        Polynomial.eval_map_apply _ _
      _ = 0 := by
        rw [Polynomial.eval_map_algebraMap, show Q = minpoly (MvPolynomial (Fin s) k) u from rfl,
          minpoly.aeval, map_zero]
  have monicQ : Q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral u)
  have baseDivisorNonzero : N.map (algebraMap k ℂ) ≠ 0 := by
    have mapIsInjective := MvPolynomial.map_injective (σ := Fin s) _ (algebraMap k ℂ).injective
    simpa only [map_zero] using mapIsInjective.ne nonzero
  intro m
  let δ : ℝ := 1 / (m + 1)
  have radiusPositive : 0 < δ := by dsimp [δ]; positivity
  let smallResidual : Set (Fin s → ℂ) :=
    {y | ‖(Q.map (coefficientsAt y)).eval (z u)‖ < δ ^ Q.natDegree}
  have smallNearCenter : smallResidual ∈ 𝓝 c := by
    change ∀ᶠ y in 𝓝 c, ‖(Q.map (coefficientsAt y)).eval (z u)‖ < δ ^ Q.natDegree
    apply (continuousResidual Q (z u)).norm.continuousAt.eventually_lt continuousAt_const
    rw [residualAtCenter, norm_zero]
    exact pow_pos radiusPositive _
  obtain ⟨y, ⟨nearCenter, withinResidual⟩, avoidsDivisor⟩ :=
    exists_near_eval_ne_zero baseDivisorNonzero
      (Filter.inter_mem (Metric.ball_mem_nhds c radiusPositive) smallNearCenter)
  have residualBound : ‖(Q.map (coefficientsAt y)).eval (z u)‖ <
      δ ^ (Q.map (coefficientsAt y)).natDegree := by
    simpa only [monicQ.natDegree_map] using (show
      ‖(Q.map (coefficientsAt y)).eval (z u)‖ < δ ^ Q.natDegree from withinResidual)
  obtain ⟨r, isRoot, rootBound⟩ := exists_root_near_of_eval_lt_pow
    (monicQ.map (coefficientsAt y)) (z u) radiusPositive residualBound
  exact ⟨y, r, nearCenter, avoidsDivisor, isRoot, by simpa only [dist_eq_norm] using rootBound⟩

end NearbySpecializedRoots
