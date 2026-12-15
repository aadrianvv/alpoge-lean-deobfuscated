import P.Hyperbolicity.M.MonicRootLocationBounds
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Algebra.MvPolynomial

/-!
Project 04, P.M21594:93–148. Given the already constructed sequence of
complex lifts, find a lift near the chosen point and off the original
hypersurface. The separator from the finite-fibre argument is an input,
as are the base divisor and the earlier construction of the lifts.
-/

namespace ComplexFibreLimitsTeaching

open Filter Topology Polynomial
open ArithmeticCore.Hyperbolic2.ComplexPointApproximation (norm_root_le_one_add_coeff_sum2)

variable {k A : Type*} [Field k] [Algebra k ℂ] [CommRing A] [domainA : IsDomain A]
  [Algebra k A] {s : ℕ} [Algebra (MvPolynomial (Fin s) k) A]

noncomputable abbrev specializeParameters (y : Fin s → ℂ) : MvPolynomial (Fin s) k →+* ℂ :=
  (MvPolynomial.aeval y : MvPolynomial (Fin s) k →ₐ[k] ℂ).toRingHom

private theorem parameterValueContinuous (p : MvPolynomial (Fin s) k) :
    Continuous fun y : Fin s → ℂ => specializeParameters y p := by
  have asOrdinaryEvaluation (y : Fin s → ℂ) :
      specializeParameters y p = MvPolynomial.eval y (MvPolynomial.map (algebraMap k ℂ) p) := by
    simp only [specializeParameters, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_def, MvPolynomial.eval_map]
  simpa only [asOrdinaryEvaluation] using
    (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap k ℂ) p))

omit domainA in
private theorem restrictionAtOwnParameters [IsScalarTower k (MvPolynomial (Fin s) k) A]
    (z : A →ₐ[k] ℂ) :
    (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      specializeParameters (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
  have same :
      z.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) A) =
        MvPolynomial.aeval (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact congrArg AlgHom.toRingHom same

omit domainA in
/-- Eventual inclusion in one compact ball per algebra element is
enough for a pointwise ultrafilter limit; there need not be a single
ball containing the values of all elements. -/
private theorem pointwiseLimitsOfIntegralLifts [IsDomain (MvPolynomial (Fin s) k)]
    [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    (U : Ultrafilter ℕ) {y : ℕ → Fin s → ℂ} {c : Fin s → ℂ}
    (baseConvergence : Tendsto y U (𝓝 c)) (w : ℕ → A →ₐ[k] ℂ)
    (restricts : ∀ m, (w m : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      specializeParameters (y m)) :
    ∀ x : A, ∃ l : ℂ, Tendsto (fun m => w m x) U (𝓝 l) := by
  intro x
  let p := minpoly (MvPolynomial (Fin s) k) x
  have monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) x)
  let radius (v : Fin s → ℂ) : ℝ :=
    1 + ∑ j ∈ Finset.range p.natDegree, ‖specializeParameters v (p.coeff j)‖
  have continuousRadius : Continuous radius :=
    continuous_const.add (continuous_finsetSum _ fun j _ => (parameterValueContinuous (p.coeff j)).norm)
  have evaluatesToZero : p.eval₂ (algebraMap (MvPolynomial (Fin s) k) A) x = 0 := by
    rw [← aeval_def, minpoly.aeval]
  have contained (m : ℕ) : ‖w m x‖ ≤ radius (y m) := by
    have transported := Polynomial.hom_eval₂ p (algebraMap (MvPolynomial (Fin s) k) A)
      (w m : A →+* ℂ) x
    rw [restricts m, evaluatesToZero, map_zero] at transported
    have root : (p.map (specializeParameters (y m))).IsRoot (w m x) := by
      simpa only [Polynomial.IsRoot, Polynomial.eval_map, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe] using transported.symm
    simpa only [radius, monic.natDegree_map, coeff_map] using
      norm_root_le_one_add_coeff_sum2 (monic.map (specializeParameters (y m))) root
  have radiusConvergence : Tendsto (radius ∘ y) U (𝓝 (radius c)) :=
    (continuousRadius.tendsto c).comp baseConvergence
  have eventualBall : ∀ᶠ m in (U : Filter ℕ), w m x ∈ Metric.closedBall (0 : ℂ) (radius c + 1) := by
    have eventualRadius := radiusConvergence.eventually
      (gt_mem_nhds (lt_add_one (radius c)))
    refine eventualRadius.mono fun m small => ?_
    have bound := (contained m).trans small.le
    simpa only [Metric.mem_closedBall, dist_zero_right] using bound
  exact (isCompact_closedBall (0 : ℂ) (radius c + 1)).ultrafilter_le_nhds'
    (U.map (fun m => w m x)) (Ultrafilter.mem_map.2 eventualBall) |>.imp fun _ h => h.2

/-- Limits commute with the algebraic operations, so the pointwise limit
of the lifts is itself a complex point. -/
private def pointOfLimits (U : Ultrafilter ℕ) (w : ℕ → A →ₐ[k] ℂ) (limit : A → ℂ)
    (converges : ∀ x, Tendsto (fun m => w m x) U (𝓝 (limit x))) : A →ₐ[k] ℂ :=
  let same (x : A) (v : ℂ) (hv : Tendsto (fun m => w m x) U (𝓝 v)) : limit x = v :=
    tendsto_nhds_unique (converges x) hv
  { toFun := limit
    map_zero' := same 0 0 (by simp)
    map_one' := same 1 1 (by simp)
    map_add' := fun x y => same (x + y) _ (by simpa only [map_add] using (converges x).add (converges y))
    map_mul' := fun x y => same (x * y) _ (by simpa only [map_mul] using (converges x).mul (converges y))
    commutes' := fun a => same _ _ (by simp) }

-- The source binder order and hypotheses are kept, including domainA.
set_option linter.unusedSectionVars false in
include domainA in
/-- Exact extracted conclusion of P.M21594:93–148. All earlier lifts,
their base and separator convergence, and the base divisor are retained. -/
theorem nearbyLiftFromSeparatedFibre [IsScalarTower k (MvPolynomial (Fin s) k) A]
    [IsDomain (MvPolynomial (Fin s) k)] [IsIntegrallyClosed (MvPolynomial (Fin s) k)]
    [Algebra.IsIntegral (MvPolynomial (Fin s) k) A]
    {ι : Type*} [Finite ι] (z : A →ₐ[k] ℂ) (u : A)
    (isolates : ∀ point : A →ₐ[k] ℂ,
      (point : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) →
      point u = z u → point = z)
    (h : A) (N : MvPolynomial (Fin s) k) (baseMultiple : h ∣ algebraMap _ A N)
    (a : ι → A) {ε : ℝ} (positive : 0 < ε)
    (y : ℕ → Fin s → ℂ) (r : ℕ → ℂ) (w : ℕ → A →ₐ[k] ℂ)
    (baseConvergence : Tendsto y atTop
      (𝓝 (fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i)))))
    (separatorConvergence : Tendsto r atTop (𝓝 (z u)))
    (restricts : ∀ m, (w m : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      specializeParameters (y m))
    (separatorValue : ∀ m, w m u = r m)
    (avoids : ∀ m, MvPolynomial.eval (y m) (N.map (algebraMap k ℂ)) ≠ 0) :
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε := by
  classical
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have refines : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let c : Fin s → ℂ := fun i => z (algebraMap (MvPolynomial (Fin s) k) A (MvPolynomial.X i))
  have baseToU : Tendsto y U (𝓝 c) := baseConvergence.mono_left refines
  choose limit converges using pointwiseLimitsOfIntegralLifts U baseToU w restricts
  let point := pointOfLimits U w limit converges
  have sameFibre : (point : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) =
      (z : A →+* ℂ).comp (algebraMap (MvPolynomial (Fin s) k) A) := by
    rw [restrictionAtOwnParameters z]
    apply RingHom.ext
    intro p
    have evaluated (m : ℕ) : w m (algebraMap (MvPolynomial (Fin s) k) A p) =
        specializeParameters (y m) p :=
      DFunLike.congr_fun (restricts m) p
    have specializationConvergence :
        Tendsto (fun m => specializeParameters (y m) p) U (𝓝 (specializeParameters c p)) :=
      ((parameterValueContinuous p).tendsto c).comp baseToU
    exact tendsto_nhds_unique (converges (algebraMap (MvPolynomial (Fin s) k) A p))
      (specializationConvergence.congr fun m => (evaluated m).symm)
  have sameOnSeparator : point u = z u :=
    tendsto_nhds_unique (converges u)
      ((separatorConvergence.mono_left refines).congr fun m => (separatorValue m).symm)
  have pointIsZ : point = z := isolates point sameFibre sameOnSeparator
  have nearCoordinates : ∀ᶠ m in (U : Filter ℕ), ∀ i, ‖w m (a i) - z (a i)‖ < ε := by
    refine Filter.eventually_all.2 fun i => ?_
    have limitIsZ : limit (a i) = z (a i) := congrArg (fun q : A →ₐ[k] ℂ => q (a i)) pointIsZ
    have towardsZ := limitIsZ ▸ converges (a i)
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 towardsZ ε positive
  have staysOpen (m : ℕ) : w m h ≠ 0 := by
    intro vanishes
    obtain ⟨g, factorization⟩ := baseMultiple
    have evaluation := DFunLike.congr_fun (restricts m) N
    have zeroOnBase : specializeParameters (y m) N = 0 := by
      rw [← evaluation]
      simp only [RingHom.comp_apply, factorization, map_mul, RingHom.coe_coe, vanishes, zero_mul]
    exact avoids m (by
      simpa only [specializeParameters, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_def, MvPolynomial.eval_map] using zeroOnBase)
  obtain ⟨m, hm⟩ := nearCoordinates.exists
  exact ⟨w m, staysOpen m, hm⟩

end ComplexFibreLimitsTeaching
