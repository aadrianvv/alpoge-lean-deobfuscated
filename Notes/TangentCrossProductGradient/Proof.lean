import P.Arithmetic.P.PlaneCurveShearStatements

namespace TangentGradientTeaching

open MvPolynomial ArithmeticCore.WeightedCopyFamily
open ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

-- project-05 · P.M23165 · lines 15–21 · adapted
private theorem matchingCoordinateProducts {F : Type} [Field F] {g w : Fin 3 → F}
    (crossZero : crossProduct g w = 0) (i j : Fin 3) :
    g i * w j = g j * w i := by
  -- The three entries of the cross product are the three pairwise minors.
  have yz : g 1 * w 2 = g 2 * w 1 :=
    sub_eq_zero.mp (by simpa [cross_apply] using congr_fun crossZero 0)
  have zx : g 2 * w 0 = g 0 * w 2 :=
    sub_eq_zero.mp (by simpa [cross_apply] using congr_fun crossZero 1)
  have xy : g 0 * w 1 = g 1 * w 0 :=
    sub_eq_zero.mp (by simpa [cross_apply] using congr_fun crossZero 2)
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact yz
    | exact yz.symm
    | exact zx
    | exact zx.symm
    | exact xy
    | exact xy.symm

-- project-05 · P.M23165 · lines 11–25 · adapted
/-- Recover the proportionality scalar at a nonzero coordinate of the normal. -/
theorem crossProductIsNonzeroNormalMultiple {F : Type} [Field F]
    {z y g : Fin 3 → F} (normalNonzero : g ≠ 0) (normalPoint : g ⬝ᵥ z = 0)
    (normalTangent : g ⬝ᵥ y = 0) (independent : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  let w := crossProduct z y
  have wNonzero : w ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr independent
  have crossZero : crossProduct g w = 0 := by
    change crossProduct g (crossProduct z y) = 0
    rw [cross_cross_eq_smul_sub_smul', normalTangent, dotProduct_comm z g, normalPoint,
      zero_smul, zero_smul, sub_zero]
  obtain ⟨pivot, pivotNonzero⟩ : ∃ k, g k ≠ 0 := by
    by_contra! allZero
    exact normalNonzero (funext allZero)
  let c := w pivot / g pivot
  have reconstruct : w = c • g := by
    funext j
    change w j = (w pivot / g pivot) * g j
    rw [div_mul_eq_mul_div, eq_div_iff pivotNonzero, mul_comm (w j), mul_comm (w pivot)]
    exact matchingCoordinateProducts crossZero pivot j
  have cNonzero : c ≠ 0 := by
    intro cZero
    exact wNonzero (by rw [reconstruct, cZero, zero_smul])
  exact ⟨c, cNonzero, reconstruct⟩

-- project-05 · P.M23165 · lines 27–42 · adapted
/-- Use one evaluation identity to transport both the point and its partials. -/
theorem gradientNonzeroAtLogSmoothPoint {F : Type} [Field F]
    {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (smooth : logSmoothPlaneCurve Λ G) (pointNonzero : z ≠ 0) (onCurve : eval z G = 0) :
    (fun i => eval z (pderiv i G)) ≠ 0 := by
  let liftPoint : Fin 3 → AlgebraicClosure F := algebraMap F (AlgebraicClosure F) ∘ z
  have zLiftNonzero : liftPoint ≠ 0 := by
    intro liftZero
    apply pointNonzero
    funext i
    exact (algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [liftPoint, Function.comp_apply, Pi.zero_apply, map_zero]
        using congr_fun liftZero i)
  have evaluateLift (p : MvPolynomial (Fin 3) F) :
      aeval liftPoint p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    rw [show liftPoint = algebraMap F (AlgebraicClosure F) ∘ z from rfl,
      aeval_algebraMap_apply, aeval_eq_eval]
  have liftOnCurve : aeval liftPoint G = 0 := by rw [evaluateLift, onCurve, map_zero]
  obtain ⟨coordinate, partialNonzero, _⟩ := smooth liftPoint zLiftNonzero liftOnCurve
  intro allPartialsZero
  apply partialNonzero
  rw [evaluateLift]
  have chosenPartialZero : eval z (pderiv coordinate G) = 0 := congr_fun allPartialsZero coordinate
  rw [chosenPartialZero, map_zero]

-- project-05 · P.M23165 · lines 44–49 · adapted
/-- Euler's homogeneous identity makes the gradient orthogonal to the point. -/
theorem gradientOrthogonalToPoint {F : Type} [Field F] {N : ℕ}
    {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (homogeneous : G.IsHomogeneous N) (onCurve : eval z G = 0) :
    (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  calc
    (fun i => eval z (pderiv i G)) ⬝ᵥ z =
        eval z (∑ i, X i * pderiv i G) := by
          rw [dotProduct_comm]
          simp only [dotProduct, map_sum, map_mul, eval_X]
    _ = eval z (N • G) := congrArg (eval z) homogeneous.sum_X_mul_pderiv
    _ = 0 := by simp [onCurve]

-- project-05 · P.M23165 · lines 51–54 · adapted
theorem gradientOrthogonalToTangent {F : Type} [Field F] {G : MvPolynomial (Fin 3) F}
    {z y : Fin 3 → F} (tangent : IsTangentVector (fun _ : Unit => G) z y) :
    (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct_comm]
  exact tangent ()

-- project-05 · P.M23165 · lines 58–62 · adapted
theorem tangentCrossProductIsGradientMultiple : TangentCrossProductGradient := by
  intro degree F _ logarithmicCoordinates G z y homogeneous smooth onCurve tangent independent
  have pointNonzero : z ≠ 0 := by simpa using independent.ne_zero 0
  have gradientNonzero := gradientNonzeroAtLogSmoothPoint smooth pointNonzero onCurve
  have orthogonalPoint := gradientOrthogonalToPoint homogeneous onCurve
  have orthogonalTangent := gradientOrthogonalToTangent tangent
  exact crossProductIsNonzeroNormalMultiple gradientNonzero orthogonalPoint orthogonalTangent independent

end TangentGradientTeaching
