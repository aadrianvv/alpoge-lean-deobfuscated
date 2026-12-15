import RationalAbc.LocalEstimate.RelativeCells

/-!
# Locating lifted subspaces by grid weight

Project 11, P.M83101. Reading of Alpöge–Anonymous–Claude.
Assume ScaleInequalities. The lift base lies in the boundary space,
which lies in the outer space. On the truncated strip the second
coordinate lies in [y − Δ, y). A grid coordinate is within 3 of y.
The lift of the boundary contains all blocks of weight at least
(1 + e)N and lies in the space of weights at least (1 − e)N.

For slot weights in [0,1], a lifted cut lies over the relaxed cut
or the region of total weight at least (1 − e)N.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open MeasureTheory
open scoped NNReal BigOperators
namespace PrimeGeometry.Estimates
open LinearSystems
open LinearSystems.Coordinates.GaussianGrid (GaussianModel PairSample BoxParameters weightedSum pairSum measurable_weightedSum)
open LinearSystems.Coordinates.WittCoordinates (Coordinate)

section Strip
variable {B : Type} (P : BoxParameters)

private theorem second_coordinate_bounds {ω : PairSample B} (h : ω ∈ P.truncatedStrip) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [BoxParameters.truncatedStrip, BoxParameters.uncutStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have hStrip := (h.1 β)
  simp only [BoxParameters.y, pairSum] at hStrip ⊢
  constructor <;> linarith [hStrip.1, hStrip.2]

private theorem truncatedStrip_subset_outer : (P.truncatedStrip : Set (PairSample B)) ⊆ P.outerRegion := by
  intro ω h
  simp only [BoxParameters.truncatedStrip, BoxParameters.uncutStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_near_grid_point [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : PairSample B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurable_y).sub_const _)) measurable_const

end Strip

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem gridWeight_one (t : Coordinate dep → ℕ) : weightedCoordinateSum p 1 t = ∑ β, coordinateWeight p t β := by
  simp [weightedCoordinateSum]

private theorem scale_absorbs_errors [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : ScaleInequalities)
    (S : ScaledSetup p dep n a e σ) :
    3 * (Fintype.card (Coordinate dep) : ℝ) +
        Fintype.card (Coordinate dep) * (boxParameters (Fintype.card (Coordinate dep)) n a e σ).Δ ≤
      e * (boxParameters (Fintype.card (Coordinate dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (Coordinate dep) : ℝ) * (boxParameters (Fintype.card (Coordinate dep)) n a e σ).Δ ∧
    (boxParameters (Fintype.card (Coordinate dep)) n a e σ).N ≤ (boxParameters (Fintype.card (Coordinate dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, hScale, -, -, hSize, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (boxParameters (Fintype.card (Coordinate dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (boxParameters (Fintype.card (Coordinate dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (Coordinate dep))]
  · rw [hR]
    nlinarith

private theorem weight_lower_bound_of_tail {P : BoxParameters} {t : Coordinate dep → ℕ} {ω : PairSample (Coordinate dep)} (hO : ω ∈ P.outerTail)
    (hg : ω ∈ P.truncatedStrip) (hω : ∀ β, |P.y ω β - coordinateWeight p t β| ≤ 3) :
    P.N - 3 * Fintype.card (Coordinate dep) ≤ weightedCoordinateSum p 1 t := by
  obtain ⟨-, hTail⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases hTail with ⟨β, hβ⟩ | h
    · simp only [BoxParameters.truncatedStrip, BoxParameters.uncutStrip, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, coordinateWeight p t β := Finset.sum_le_sum fun β _ => by
    linarith [(second_coordinate_bounds P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [gridWeight_one]
  linarith

theorem liftWeightBounds : WeightBoundInput := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨hError, hNonneg, hRadius⟩ := scale_absorbs_errors scale S
  have he := S.sizes.tolerance.1
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  have hO : ∀ {t : Coordinate dep → ℕ} {ω : PairSample (Coordinate dep)}, ω ∈ P.outerTail → ω ∈ P.truncatedStrip →
      (∀ β, |P.y ω β - coordinateWeight p t β| ≤ 3) → (1 - e) * P.N ≤ weightedCoordinateSum p 1 t :=
    fun hO hg hω => by linarith [weight_lower_bound_of_tail (p := p) hO hg hω]
  have mOuter := P.measurable_outerRegion (B := Coordinate dep)
  have mTail := P.measurable_outerTail (B := Coordinate dep)
  have mStrip := P.measurable_truncatedStrip (B := Coordinate dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cell_mono_ae (mOuter.diff mStrip) mTail
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra hTail
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hTail
    refine hg ⟨fun β => ⟨(hM β).1, hTail.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [hTail.2]
  · exact S.X.C.cell_mono_ae mTail mOuter Set.inter_subset_left.eventuallyLE
  · refine S.Z.G.gridSpace_le fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cell_mono_ae (mStrip.inter (measurable_near_grid_point _ _ _)) mTail
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨truncatedStrip_subset_outer _ hg, .inr ?_⟩)
    have key : ∑ β, (coordinateWeight p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(second_coordinate_bounds _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, coordinateWeight p t β := by
      simpa [gridWeight_one] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ mTail).trans
      (S.Z.G.gridSpace_mono fun t ⟨ω, ⟨hTail, hg⟩, hω⟩ _ => hO hTail hg hω)
  · intro w γ hw
    have mHalfspace : MeasurableSet {ω : PairSample (Coordinate dep) | γ * P.N ≤ weightedSum 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_weightedSum _ _)
    have hCutCell : originalAtom S.X.toGaussianModel P (.c w γ) =
        S.X.C.cell (P.outerRegion ∩ {ω | γ * P.N ≤ weightedSum 0 (fun β => w β.1.1) ω} ∪ P.outerTail) := by
      rw [originalAtom, S.X.zero_eq_cell, GaussianModel.M, GaussianModel.boundarySpace, ← S.X.C.cellInter _ _ mOuter mHalfspace,
        ← S.X.C.cellUnion _ _ (mOuter.inter mHalfspace) mTail]
    rw [hCutCell]
    refine (S.Z.L.lift_le _ ((mOuter.inter mHalfspace).union mTail)).trans
      (S.Z.G.gridSpace_mono fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | hTail
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, weightedSum, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * coordinateWeight p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ coordinateWeight p t β := by
            linarith [(second_coordinate_bounds _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ weightedCoordinateSum p (fun l => (w l : ℝ)) t
      simp only [weightedCoordinateSum]
      nlinarith
    · exact .inr (hO hTail hg hω)

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
