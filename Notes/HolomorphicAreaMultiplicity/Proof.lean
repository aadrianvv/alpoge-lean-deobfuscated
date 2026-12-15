module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Complex

@[expose] public section

/-!
# Holomorphic area counted with multiplicity

Partition the noncritical points into injective charts. On each piece the
Jacobian integral is its image area, and the sum of the image indicators
counts at most one point from each piece of the fibre.
-/

namespace HolomorphicAreaMultiplicityTeaching

open MeasureTheory Set

-- project-02 · P.M91308 · lines 7–12 and 23–31 · adapted
private theorem realJacobianOfComplexMultiplication (c : ℂ) :
    (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have asMultiplication :
      ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext z
    simp
  rw [ContinuousLinearMap.det, asMultiplication, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

private theorem areaOnInjectivePiece {f : ℂ → ℂ} {V P : Set ℂ}
    (openV : IsOpen V) (holomorphic : DifferentiableOn ℂ f V)
    (measurableP : MeasurableSet P) (insideV : P ⊆ V) (injectiveP : InjOn f P) :
    ∫⁻ x in P, ENNReal.ofReal (‖deriv f x‖ ^ 2) = volume (f '' P) := by
  have realDerivative : ∀ x ∈ P,
      HasFDerivWithinAt f (deriv f x • (1 : ℂ →L[ℝ] ℂ)) P x := fun x hx =>
    (holomorphic.differentiableAt (openV.mem_nhds (insideV hx))).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume measurableP realDerivative injectiveP]
  exact lintegral_congr fun x => by
    rw [realJacobianOfComplexMultiplication, abs_of_nonneg (sq_nonneg _)]

-- project-02 · P.M91308 · lines 14–21 · adapted
private theorem injectiveNearNoncritical {f : ℂ → ℂ} {V : Set ℂ} (openV : IsOpen V)
    (holomorphic : DifferentiableOn ℂ f V) {x : ℂ} (insideV : x ∈ V) (noncritical : deriv f x ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ InjOn f U := by
  have invertibleDerivative :=
    (holomorphic.analyticOnNhd openV x insideV).hasStrictDerivAt.hasStrictFDerivAt_equiv noncritical
  let chart := invertibleDerivative.toOpenPartialHomeomorph f
  refine ⟨chart.source ∩ V, chart.open_source.inter openV,
    ⟨invertibleDerivative.mem_toOpenPartialHomeomorph_source, insideV⟩, inter_subset_right, ?_⟩
  have injective := chart.injOn.mono (inter_subset_left (t := V))
  rwa [show (chart : ℂ → ℂ) = f from
    invertibleDerivative.toOpenPartialHomeomorph_coe] at injective

-- project-02 · P.M91308 · lines 43–78 · adapted
/-- Cover regular points by countably many charts and assign each point to
its first chart, so the resulting source pieces do not overlap. -/
private theorem injectivePartition {f : ℂ → ℂ} {regular V : Set ℂ}
    (measurableRegular : MeasurableSet regular)
    (charts : ∀ x ∈ regular, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ InjOn f U) :
    ∃ P : ℕ → Set ℂ, (∀ m, MeasurableSet (P m)) ∧ (∀ m, P m ⊆ regular) ∧
      (∀ m, P m ⊆ V) ∧ (∀ m, InjOn f (P m)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ regular = ⋃ m, P m := by
  classical
  have chartAt (x : ℂ) : ∃ U, IsOpen U ∧ U ⊆ V ∧ InjOn f U ∧ (x ∈ regular → x ∈ U) := by
    by_cases inside : x ∈ regular
    · obtain ⟨U, openU, memU, subV, injectiveU⟩ := charts x inside
      exact ⟨U, openU, subV, injectiveU, fun _ => memU⟩
    · exact ⟨∅, isOpen_empty, empty_subset V, injOn_empty f, fun hx => (inside hx).elim⟩
  choose U openU subV injectiveU contains using chartAt
  obtain ⟨centers, -, countableCenters, covered⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin (s := regular) (f := U)
      (fun x hx => mem_nhdsWithin_of_mem_nhds ((openU x).mem_nhds (contains x hx)))
  obtain ⟨index, inRange⟩ := Set.countable_iff_exists_subset_range.mp countableCenters
  let Q : ℕ → Set ℂ := fun m => U (index m)
  have chartCover : regular ⊆ ⋃ m, Q m := by
    intro x hx
    obtain ⟨y, center, xy⟩ := mem_iUnion₂.mp (covered hx)
    obtain ⟨m, rfl⟩ := inRange center
    exact mem_iUnion.mpr ⟨m, xy⟩
  let P : ℕ → Set ℂ := fun m => regular ∩ disjointed Q m
  have pieceInChart (m : ℕ) : P m ⊆ Q m := inter_subset_right.trans (disjointed_subset Q m)
  refine ⟨P, fun m => measurableRegular.inter (MeasurableSet.disjointed
      (fun j => (openU (index j)).measurableSet) m), fun _ => inter_subset_left,
    fun m => (pieceInChart m).trans (subV (index m)),
    fun m => (injectiveU (index m)).mono (pieceInChart m),
    fun i j distinct => (disjoint_disjointed Q distinct).mono inter_subset_right inter_subset_right,
    ?_⟩
  refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
  intro x hx
  have inSomeChart := chartCover hx
  rw [← iUnion_disjointed] at inSomeChart
  obtain ⟨m, hm⟩ := mem_iUnion.mp inSomeChart
  exact mem_iUnion.mpr ⟨m, hx, hm⟩

-- project-02 · P.M91308 · lines 83–116 · adapted
/-- Each occupied image piece yields a different point of the same fibre. -/
private theorem imageMultiplicityBound {f : ℂ → ℂ} {S : Set ℂ} {n : ℕ}
    (P : ℕ → Set ℂ) (piecesInS : ∀ m, P m ⊆ S)
    (disjointPieces : Pairwise (Function.onFun Disjoint P))
    (insideDisk : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (fibreBound : ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, f s = f t) → T.card ≤ n)
    (w : ℂ) :
    (∑' m, (f '' P m).indicator 1 w) ≤
      (n : ENNReal) * (Metric.closedBall (0 : ℂ) 1).indicator 1 w := by
  classical
  by_cases onDisk : w ∈ Metric.closedBall (0 : ℂ) 1
  · rw [indicator_of_mem onDisk, Pi.one_apply, mul_one]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    let occupied := (Finset.range N).filter fun m => w ∈ f '' P m
    have counts : ∑ m ∈ Finset.range N, (f '' P m).indicator (1 : ℂ → ENNReal) w = occupied.card := by
      simp [occupied, indicator_apply]
    have witness : ∀ m ∈ occupied, ∃ x ∈ P m, f x = w :=
      fun m hm => (Finset.mem_filter.mp hm).2
    choose! point inPiece mapsTo using witness
    have distinctWitnesses : InjOn point occupied := by
      intro i hi j hj samePoint
      by_contra distinct
      exact Set.disjoint_left.mp (disjointPieces distinct) (inPiece i hi) (samePoint ▸ inPiece j hj)
    have pointsLieInS : ↑(occupied.image point) ⊆ S := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact piecesInS m (inPiece m hm)
    have sameFibre : ∀ x ∈ occupied.image point, ∀ y ∈ occupied.image point, f x = f y := by
      intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact (mapsTo i hi).trans (mapsTo j hj).symm
    rw [counts]
    exact_mod_cast (Finset.card_image_of_injOn distinctWitnesses ▸ fibreBound _ pointsLieInS sameFibre)
  · have noHit (m : ℕ) : (f '' P m).indicator (1 : ℂ → ENNReal) w = 0 := by
      refine indicator_of_notMem (fun hit => onDisk ?_) _
      obtain ⟨x, hx, rfl⟩ := hit
      exact mem_closedBall_zero_iff.mpr (insideDisk x (piecesInS m hx))
    simp [noHit]

-- project-02 · P.M91308 · lines 33–134 · adapted
theorem holomorphicAreaLeMultiplicityTimesPi {f : ℂ → ℂ} {V S : Set ℂ} {n : ℕ}
    (openV : IsOpen V) (holomorphic : DifferentiableOn ℂ f V)
    (measurableS : MeasurableSet S) (insideV : S ⊆ V)
    (insideDisk : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (fibreBound : ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, f s = f t) → T.card ≤ n) :
    ∫⁻ x in S, ENNReal.ofReal (‖deriv f x‖ ^ 2) ≤ n * ENNReal.ofReal Real.pi := by
  classical
  let critical : Set ℂ := deriv f ⁻¹' {0}
  let regular : Set ℂ := S \ critical
  let jacobian : ℂ → ENNReal := fun x => ENNReal.ofReal (‖deriv f x‖ ^ 2)
  have criticalMeasurable : MeasurableSet critical := measurable_deriv f (measurableSet_singleton 0)
  have regularMeasurable : MeasurableSet regular := measurableS.diff criticalMeasurable
  have charts (x : ℂ) (hx : x ∈ regular) :
      ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ InjOn f U :=
    injectiveNearNoncritical openV holomorphic (insideV hx.1) hx.2
  obtain ⟨P, measurableP, piecesRegular, piecesInV, injectiveP, disjointP, partition⟩ :=
    injectivePartition regularMeasurable charts
  have piecesInS (m : ℕ) : P m ⊆ S := (piecesRegular m).trans sdiff_subset
  have measurableImages (m : ℕ) : MeasurableSet (f '' P m) :=
    (measurableP m).image_of_continuousOn_injOn
      (holomorphic.continuousOn.mono (piecesInV m)) (injectiveP m)

  -- The critical set contributes exactly zero to the Jacobian integral.
  have criticalZero : ∫⁻ x in S ∩ critical, jacobian x = 0 := by
    rw [setLIntegral_congr_fun (measurableS.inter criticalMeasurable) (g := fun _ => 0)
      (fun x hx => by
        have derivativeZero : deriv f x = 0 := hx.2
        simp [jacobian, derivativeZero]), lintegral_zero]
  have split : (S ∩ critical) ∪ regular = S := inter_union_sdiff S critical
  have disjointCritical : Disjoint (S ∩ critical) regular :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have reduceToRegular : (∫⁻ x in S, jacobian x) = ∫⁻ x in regular, jacobian x := by
    conv_lhs => rw [← split]
    rw [lintegral_union regularMeasurable disjointCritical, criticalZero, zero_add]

  -- On the regular pieces, change variables before bounding multiplicity.
  have areaWithMultiplicity :
      (∫⁻ x in regular, jacobian x) = ∫⁻ w, ∑' m, (f '' P m).indicator 1 w := by
    calc
      (∫⁻ x in regular, jacobian x) = ∑' m, volume (f '' P m) := by
        rw [partition, lintegral_iUnion measurableP disjointP]
        exact tsum_congr fun m =>
          areaOnInjectivePiece openV holomorphic (measurableP m) (piecesInV m) (injectiveP m)
      _ = ∫⁻ w, ∑' m, (f '' P m).indicator 1 w := by
        rw [lintegral_tsum fun m => (measurable_one.indicator (measurableImages m)).aemeasurable]
        exact tsum_congr fun m => (lintegral_indicator_one (measurableImages m)).symm
  calc
    (∫⁻ x in S, jacobian x) = ∫⁻ w, ∑' m, (f '' P m).indicator 1 w :=
      reduceToRegular.trans areaWithMultiplicity
    _ ≤ ∫⁻ w, (n : ENNReal) * (Metric.closedBall (0 : ℂ) 1).indicator 1 w :=
      lintegral_mono (imageMultiplicityBound P piecesInS disjointP insideDisk fibreBound)
    _ = n * ENNReal.ofReal Real.pi := by
      rw [lintegral_const_mul _ (measurable_one.indicator Metric.isClosed_closedBall.measurableSet),
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet, Complex.volume_closedBall]
      simp [ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal]

end HolomorphicAreaMultiplicityTeaching
