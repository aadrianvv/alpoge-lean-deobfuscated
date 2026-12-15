module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

/-!
# Logarithmic height under extension of number fields

For a finite tuple over `K`, moving to `L` multiplies its (unnormalized) logarithmic
height by `finrank K L`. The two products in the multiplicative height scale for
different reasons: multiplicity of infinite places and norm of an extended ideal.
-/

namespace NumberFieldHeightExtensionTeaching

open NumberField Height Module

open InfinitePlace in
private theorem liesOverRestriction {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : InfinitePlace L) :
    w.LiesOver (w.comap (algebraMap K L)) :=
  ⟨rfl⟩

section InfinitePlaces

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Classical in
open InfinitePlace in
/-- Over a fixed place, the relative weight is one for an unramified place
and two when a real place becomes complex. The total relative weight is the degree. -/
private theorem multiplicityOverPlace (v : InfinitePlace K) :
    ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, w.mult = finrank K L * v.mult := by
  have liesOverIffRestriction (w : InfinitePlace L) :
      w.LiesOver v ↔ w.comap (algebraMap K L) = v :=
    ⟨fun _ => LiesOver.comap_eq w v, fun restriction => restriction ▸ liesOverRestriction w⟩
  have relativeMultiplicity (w : InfinitePlace L) (restriction : w.comap (algebraMap K L) = v) :
      w.mult = v.mult * if w.IsUnramified K then 1 else 2 := by
    by_cases unramified : w.IsUnramified K
    · have weightsAgree : w.mult = v.mult := by rw [← restriction, unramified.eq]
      simpa [unramified] using weightsAgree
    · obtain ⟨complexTop, realBase⟩ := isRamified_iff.1 unramified
      rw [restriction] at realBase
      simp [unramified, complexTop.mult_eq_two, realBase.mult_eq_one]
  have sumRelativeWeights :
      (∑ w : InfinitePlace L with w.comap (algebraMap K L) = v,
        if w.IsUnramified K then 1 else 2) = finrank K L := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
      ← unramifedPlacesOver_ncard_add_eq_finrank (L := L) v]
    congr 1
    · rw [unramifiedPlacesOver, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
        Finset.filter_filter]
      simp only [liesOverIffRestriction]
    · rw [ramifiedPlacesOver, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
        Finset.filter_filter, mul_comm]
      simp only [liesOverIffRestriction]
  calc
    (∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, w.mult) =
        ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v,
          v.mult * if w.IsUnramified K then 1 else 2 := by
      exact Finset.sum_congr rfl fun w hw => relativeMultiplicity w (Finset.mem_filter.1 hw).2
    _ = finrank K L * v.mult := by rw [← Finset.mul_sum, sumRelativeWeights, mul_comm]

open InfinitePlace in
/-- Group the product by the restriction of each infinite place to the base field. -/
private theorem groupArchimedeanProduct (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun w : InfinitePlace L => w.comap (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have fiberProduct :
      (∏ w : InfinitePlace L with w.comap (algebraMap K L) = v,
        g (w.comap (algebraMap K L)) ^ w.mult) =
        g v ^ (∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, w.mult) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
  rw [fiberProduct, multiplicityOverPlace, ← pow_mul, mul_comm]

end InfinitePlaces

section IntegralCoordinates

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- At finite places the height factor is the reciprocal of the norm of the ideal
spanned by the integral coordinates. Extending that ideal raises its norm to `[L:K]`. -/
private theorem multiplicativeHeightOfIntegralTuple {ι : Type} [Finite ι] (a : ι → 𝓞 K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight (fun i => (a i : K)) ^ finrank K L := by
  rcases eq_or_ne a 0 with rfl | tupleNonzero
  · simp
  let b : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (a i)
  have coordinatesInL : (fun i => algebraMap K L (a i)) = fun i => (b i : L) := by
    funext i
    rfl
  -- One nonzero coordinate witnesses all the nonzero tuples used below.
  obtain ⟨i, coordinateNonzero⟩ := Function.ne_iff.mp tupleNonzero
  have extensionCoordinateNonzero : b i ≠ 0 := by
    simpa [b] using coordinateNonzero
  have integralTupleNonzero : b ≠ 0 :=
    Function.ne_iff.mpr ⟨i, extensionCoordinateNonzero⟩
  have baseTupleNonzero : (fun i => (a i : K)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i, by simpa using coordinateNonzero⟩
  have extensionTupleNonzero : (fun i => (b i : L)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i, by simpa using extensionCoordinateNonzero⟩
  have archPower : ∏ w : InfinitePlace L, (⨆ i, w (b i : L)) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (a i : K)) ^ v.mult) ^ finrank K L := by
    rw [← groupArchimedeanProduct]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
  have coordinateIdealMap :
      Ideal.span (Set.range b) = (Ideal.span (Set.range a)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have coordinateNormPower : ((Ideal.span (Set.range b)).absNorm : ℝ) =
      ((Ideal.span (Set.range a)).absNorm : ℝ) ^ finrank K L := by
    rw [coordinateIdealMap, Ideal.absNorm_algebraMap,
      ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Nat.cast_pow]
  have finitePower : (∏ᶠ w : FinitePlace L, ⨆ i, w (b i : L)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (a i : K)) ^ finrank K L := by
    have baseFiniteFactor := absNorm_mul_finprod_finitePlace_eq_one tupleNonzero
    have extensionFiniteFactor := absNorm_mul_finprod_finitePlace_eq_one integralTupleNonzero
    rw [coordinateNormPower] at extensionFiniteFactor
    rw [eq_inv_of_mul_eq_one_right extensionFiniteFactor,
      eq_inv_of_mul_eq_one_right baseFiniteFactor, inv_pow]
  rw [coordinatesInL, NumberField.mulHeight_eq extensionTupleNonzero,
    NumberField.mulHeight_eq baseTupleNonzero, archPower, finitePower, mul_pow]

end IntegralCoordinates

/-- The same denominator clears all coordinates in both fields. Multiplicative
height is unchanged by that scalar, so the integral formula applies before taking logs. -/
theorem logarithmicHeightScalesInExtension
    {K L ι : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Finite ι] (x : ι → K) :
    logHeight (fun i => algebraMap K L (x i)) = finrank K L * logHeight x := by
  obtain ⟨⟨c, nonZeroDivisor⟩, denominatorClears⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) x
  choose a clearedCoordinate using denominatorClears
  have denominatorNonzero : (c : K) ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero nonZeroDivisor
  have baseCleared : (c : K) • x = fun i => (a i : K) := by
    funext i
    simpa [Algebra.smul_def] using (clearedCoordinate i).symm
  have extensionCleared :
      algebraMap K L (c : K) • (fun i => algebraMap K L (x i)) =
        fun i => algebraMap K L (a i) := by
    funext i
    simpa [Algebra.smul_def] using congrArg (algebraMap K L) (clearedCoordinate i).symm
  have baseHeight : mulHeight x = mulHeight (fun i => (a i : K)) := by
    rw [← mulHeight_smul_eq_mulHeight x denominatorNonzero, baseCleared]
  have extensionHeight :
      mulHeight (fun i => algebraMap K L (x i)) = mulHeight (fun i => algebraMap K L (a i)) := by
    rw [← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr denominatorNonzero),
      extensionCleared]
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, extensionHeight, baseHeight,
    multiplicativeHeightOfIntegralTuple, Real.log_pow]

end NumberFieldHeightExtensionTeaching
