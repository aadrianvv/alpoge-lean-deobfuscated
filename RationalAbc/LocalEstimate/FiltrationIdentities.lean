import RationalAbc.LocalEstimate.FiltrationOpposition
import RationalAbc.LocalEstimate.LatticeUltraproduct

/-!
# When can a shift of a filtration be undone?

P.M17602 exposes the indicator and opposition lemmas on the filtration
type. Fix opposite filtrations n and n'. Restrict attention to the test
filtrations whose steps cancel against this pair. Cone orthogonality
identifies this class as a closed convex set. On that set, adding n
preserves distances and can be undone by adding n'. The associativity
formula also has explicit cancellation hypotheses.

The second part studies maps induced by a value- and top-preserving
order homomorphism. These maps are 1-Lipschitz. Preservation of the
pairing for a single pair suffices to carry its sum to the sum of the
images. With meet preservation the map is an isometry and respects
all sums. Apply dist_mapBounded_le with C = 1 to see that interval
restriction cannot increase distance.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M17602
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration

variable {L : Type*} [CompleteValuedLattice L]
open MetricCone

theorem coneInner_indicator_supermodular (x : LatticeFiltration L) (S T : L) :
    coneInner (indicatorFiltration S) x + coneInner (indicatorFiltration T) x ≤ coneInner (indicatorFiltration (S ⊔ T)) x + coneInner (indicatorFiltration (S ⊓ T)) x := IndicatorProof.coneInner_indicator_supermodular x S T

theorem coneInner_eq_integratedDegree (z x : LatticeFiltration L) : coneInner z x = integratedDegree (fun S => coneInner (indicatorFiltration S) x) z := IndicatorProof.coneInner_eq_integratedDegree z x

theorem coneInner_indicator_top (x : LatticeFiltration L) : coneInner (indicatorFiltration ⊤) x = x.firstMoment := by rw [indicator_top, coneInner_const, one_mul]

theorem abs_coneInner_indicator_sub_le (S T : L) (x : LatticeFiltration L) :
    |coneInner (indicatorFiltration S) x - coneInner (indicatorFiltration T) x| ≤ coneNorm x * √(ValuedLattice.latticeDistance S T) := IndicatorProof.abs_coneInner_indicator_sub_le S T x

theorem coneInner_indicator_mono (S : L) {x y : LatticeFiltration L} (h : x ≤ y) : coneInner (indicatorFiltration S) x ≤ coneInner (indicatorFiltration S) y := IndicatorProof.coneInner_indicator_mono S h

theorem firstMoment_mono {x y : LatticeFiltration L} (h : x ≤ y) : x.firstMoment ≤ y.firstMoment := by simpa [coneInner_indicator_top] using coneInner_indicator_mono ⊤ h

theorem eq_of_le_of_firstMoment_ge {x y : LatticeFiltration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := IndicatorProof.eq_of_le_of_firstMoment_ge h hm

theorem step_greatest_maximizer (x : LatticeFiltration L) (a : ℝ) (S : L) :
    coneInner (indicatorFiltration S) x - a * val S ≤ coneInner (indicatorFiltration (x.step a)) x - a * val (x.step a) ∧
    (coneInner (indicatorFiltration (x.step a)) x - a * val (x.step a) ≤ coneInner (indicatorFiltration S) x - a * val S → S ≤ x.step a) := IndicatorProof.step_greatest_maximizer x a S

theorem IsOpposite.symm {x x' : LatticeFiltration L} (h : IsOpposite x x') : IsOpposite x' x := (box_comm _ _).trans h

theorem IsOpposite.smul {x x' : LatticeFiltration L} (h : IsOpposite x x') (a : ℝ≥0) : IsOpposite (a • x) (a • x') := opposite_smul h a

theorem IsOpposite.distribution {x x' : LatticeFiltration L} (h : IsOpposite x x') : x'.distribution = x.distribution.map Neg.neg := IndicatorProof.distribution_of_opposite h

theorem IsOpposite.firstMoment {x x' : LatticeFiltration L} (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := IndicatorProof.firstMoment_of_opposite h

theorem IsOpposite.isCompl_of_no_atom {x x' : LatticeFiltration L} (h : IsOpposite x x') {a : ℝ} (ha : x.distribution {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := IndicatorProof.isCompl_of_opposite_of_no_atom h ha

theorem IsOpposite.isCompl_iSup {x x' : LatticeFiltration L} (h : IsOpposite x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := IndicatorProof.isCompl_iSup_of_opposite h a

theorem opposite_of_dense_isCompl {x x' : LatticeFiltration L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := IndicatorProof.opposite_of_dense_isCompl hD h

theorem IsOpposite.comp {x x' : LatticeFiltration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hφ' : MonotoneLinearGrowth fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := IndicatorProof.opposite_comp h φ hφ hφ'

theorem IsOpposite.coneInner_sum_nonpos {x x' : LatticeFiltration L} (h : IsOpposite x x') (z : LatticeFiltration L) : coneInner z x + coneInner z x' ≤ 0 := opposite_sum_le h z

theorem IsOpposite.cancelsOnSteps_iff {x x' : LatticeFiltration L} (h : IsOpposite x x') (z : LatticeFiltration L) : CancelsOnSteps x x' z ↔ coneInner z x + coneInner z x' = 0 :=
  IndicatorProof.cancelsOnSteps_iff h z

theorem IsOpposite.cancelsOnSteps_iff_orthogonal {x x' : LatticeFiltration L} (h : IsOpposite x x') {z : LatticeFiltration L} : CancelsOnSteps x x' z ↔ IsConeOrthogonal x x' z := h.cancelsOnSteps_iff z

theorem IsOpposite.cancelsOnIndicator_iff_split {x x' : LatticeFiltration L} (h : IsOpposite x x') (S : L) : CancelsOnIndicator x x' S ↔
    ∀ a, x.distribution {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := IndicatorProof.cancelsOnIndicator_iff_split h S

theorem CancelsOnIndicator.symm {x x' : LatticeFiltration L} {S : L} (h : CancelsOnIndicator x x' S) : CancelsOnIndicator x' x S := (add_comm _ _).trans h

theorem CancelsOnSteps.symm {x x' z : LatticeFiltration L} (h : CancelsOnSteps x x' z) : CancelsOnSteps x' x z := fun a => (h a).symm

theorem IsOpposite.cancelsOnIndicator_closed {x x' : LatticeFiltration L} (h : IsOpposite x x') : CancelsOnIndicator x x' ⊥ ∧ CancelsOnIndicator x x' ⊤ ∧
    SupClosed {S | CancelsOnIndicator x x' S} ∧ InfClosed {S | CancelsOnIndicator x x' S} ∧
    ValuedLattice.valClosure {S | CancelsOnIndicator x x' S} ⊆ {S | CancelsOnIndicator x x' S} := IndicatorProof.cancelsOnIndicator_closed h

theorem IsOpposite.cancelsOnIndicator_comp {x x' : LatticeFiltration L} (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hφ' : MonotoneLinearGrowth fun a => -φ (-a))
    {S : L} (hS : CancelsOnIndicator x x' S) : CancelsOnIndicator (LatticeFiltration.comp φ hφ x) (LatticeFiltration.comp _ hφ' x') S := IndicatorProof.cancelsOnIndicator_comp h φ hφ hφ' hS

section Shift

variable {n n' x y z : LatticeFiltration L} (h : IsOpposite n n')

include h

theorem IsOpposite.cancels_left : CancelsOnSteps n n' n := h.cancelsOnSteps_iff_orthogonal.2 (opposite_self h)

theorem IsOpposite.cancels_right : CancelsOnSteps n n' n' := h.symm.cancels_left.symm

theorem IsOpposite.cancels_const (c : ℝ) : CancelsOnSteps n n' (const c) :=
  (h.cancelsOnSteps_iff _).2 (by rw [coneInner_const, coneInner_const, h.firstMoment]; ring)

theorem IsOpposite.cancels_smul (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps n n' (a • x) :=
  h.cancelsOnSteps_iff_orthogonal.2 ((h.cancelsOnSteps_iff_orthogonal.1 hx).smul_right a)

theorem IsOpposite.cancels_box (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : CancelsOnSteps n n' (x ⊞₂ y) :=
  h.cancelsOnSteps_iff_orthogonal.2 (IsConeOrthogonal.box h (h.cancelsOnSteps_iff_orthogonal.1 hx) (h.cancelsOnSteps_iff_orthogonal.1 hy))

theorem IsOpposite.closedConvex_cancels : HadamardSpace.ClosedConvex {z | CancelsOnSteps n n' z} := by
  simpa only [h.cancelsOnSteps_iff_orthogonal] using closedConvex_orthogonal h

theorem IsOpposite.smul_cancels (hx : CancelsOnSteps n n' x) (a : ℝ≥0) : CancelsOnSteps (a • n) (a • n') x :=
  (h.smul a).cancelsOnSteps_iff_orthogonal.2 ((h.cancelsOnSteps_iff_orthogonal.1 hx).smul_left a)

-- Both shifts are cone sums. The hypothesis on x permits the cancellation.
theorem IsOpposite.undo_shift (hx : CancelsOnSteps n n' x) : x ⊞₂ n ⊞₂ n' = x := IsConeOrthogonal.undo h (h.cancelsOnSteps_iff_orthogonal.1 hx)

theorem IsOpposite.pair_box (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : coneInner n (x ⊞₂ y) = coneInner n x + coneInner n y :=
  IsConeOrthogonal.pair_box h (h.cancelsOnSteps_iff_orthogonal.1 hx) (h.cancelsOnSteps_iff_orthogonal.1 hy)

theorem IsOpposite.pair_shift (hx : CancelsOnSteps n n' x) (hz : CancelsOnSteps n n' z) : coneInner z (x ⊞₂ n) = coneInner z x + coneInner z n :=
  IsConeOrthogonal.pair_shift h (h.cancelsOnSteps_iff_orthogonal.1 hx) (h.cancelsOnSteps_iff_orthogonal.1 hz)

theorem IsOpposite.dist_box_right (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  IsConeOrthogonal.dist_box_right h (h.cancelsOnSteps_iff_orthogonal.1 hx) (h.cancelsOnSteps_iff_orthogonal.1 hy)

theorem IsOpposite.box_assoc_right (hx : CancelsOnSteps n n' x) (hy : CancelsOnSteps n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  IsConeOrthogonal.box_assoc h (h.cancelsOnSteps_iff_orthogonal.1 hx) (h.cancelsOnSteps_iff_orthogonal.1 hy)

end Shift

theorem IsOpposite.box_right_injective {x x' z z' : LatticeFiltration L} (h : IsOpposite x x') (hz : CancelsOnSteps x x' z) (hz' : CancelsOnSteps x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' := by rw [← h.undo_shift hz, e, h.undo_shift hz']

section ValuePreserving

variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem coneInner_le_and_coneNorm_eq_map (x y : LatticeFiltration L) :
    coneInner x y ≤ coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) ∧ coneNorm (mapPreserving f hVal ht x) = coneNorm x := IndicatorProof.coneInner_le_and_coneNorm_eq_map f hVal ht x y

theorem mapPreserving_smul (t : ℝ≥0) (x : LatticeFiltration L) : mapPreserving f hVal ht (t • x) = t • mapPreserving f hVal ht x := map_scale f hVal ht t x

theorem mapPreserving_zero : mapPreserving f hVal ht 0 = 0 := map_const f hVal ht 0

-- The two norms stay fixed and the cross term can only increase.
theorem lipschitz_mapPreserving : LipschitzWith 1 (mapPreserving f hVal ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (coneInner_le_and_coneNorm_eq_map f hVal ht x y).1
  rw [dist_sq_eq, dist_sq_eq, (coneInner_le_and_coneNorm_eq_map f hVal ht x y).2, (coneInner_le_and_coneNorm_eq_map f hVal ht y x).2]
  linarith

theorem dist_map_of_coneInner_eq {x y : LatticeFiltration L} (h : coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = coneInner x y) :
    dist (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq, dist_sq_eq, (coneInner_le_and_coneNorm_eq_map f hVal ht x y).2, (coneInner_le_and_coneNorm_eq_map f hVal ht y x).2, h]

theorem map_box_of_dist_eq {x y : LatticeFiltration L} (h : dist (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = dist x y) :
    mapPreserving f hVal ht (x ⊞₂ y) = mapPreserving f hVal ht x ⊞₂ mapPreserving f hVal ht y :=
  map_box_of_preserved_distance (lipschitz_mapPreserving f hVal ht) (mapPreserving_smul f hVal ht) h

theorem map_box_of_coneInner_eq (x y : LatticeFiltration L) (h : coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = coneInner x y) :
    mapPreserving f hVal ht (x ⊞₂ y) = mapPreserving f hVal ht x ⊞₂ mapPreserving f hVal ht y :=
  map_box_of_dist_eq f hVal ht (dist_map_of_coneInner_eq f hVal ht h)

theorem jointMeasure_map_of_coneInner_le {x y : LatticeFiltration L} (h : coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) ≤ coneInner x y) :
    jointMeasure (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = jointMeasure x y := IndicatorProof.jointMeasure_map_of_coneInner_le f hVal ht h

theorem IsOpposite.mapPreserving {x x' : LatticeFiltration L} (h : IsOpposite x x') (e : dist (mapPreserving f hVal ht x) (mapPreserving f hVal ht x') = dist x x') :
    IsOpposite (mapPreserving f hVal ht x) (mapPreserving f hVal ht x') := by
  rw [IsOpposite, ← map_box_of_dist_eq f hVal ht e, h, mapPreserving_zero]

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)

include hi

theorem isometry_mapPreserving : Isometry (mapPreserving f hVal ht) := .of_dist_eq (dist_mapPreserving f hVal ht hi)

theorem jointMeasure_mapPreserving (x y : LatticeFiltration L) : jointMeasure (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = jointMeasure x y :=
  jointMeasure_unique _ _ fun a b => by rw [jointMeasure_Ici_prod_Ici, step_map, step_map, ← hi, hVal]

theorem coneInner_mapPreserving (x y : LatticeFiltration L) : coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = coneInner x y :=
  isometry_coneInner (isometry_mapPreserving f hVal ht hi) (mapPreserving_zero f hVal ht) x y

theorem mapPreserving_box (x y : LatticeFiltration L) : mapPreserving f hVal ht (x ⊞₂ y) = mapPreserving f hVal ht x ⊞₂ mapPreserving f hVal ht y :=
  map_box_of_dist_eq f hVal ht (dist_mapPreserving f hVal ht hi x y)

theorem range_mapPreserving : Set.range (mapPreserving f hVal ht) = {y | ∀ a, y.step a ∈ Set.range f} := IndicatorProof.range_mapPreserving f hVal ht hi

end ValuePreserving

theorem dist_mapBounded_le {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ) (hValBound ht hb) (x y : LatticeFiltration L) :
    dist (mapBounded f C hValBound ht hb x) (mapBounded f C hValBound ht hb y) ≤ √C * dist x y := IndicatorProof.dist_mapBounded_le f C hValBound ht hb x y

instance instFactBotLE (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩

instance instFactLETop (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩

theorem lipschitz_restrictInterval (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (restrictInterval b a) :=
  .mk_one fun x y => (dist_mapBounded_le (intervalProjection b a) 1 _ _ _ x y).trans_eq (by simp)

theorem firstMoment_restrictInterval (b a : L) [Fact (b ≤ a)] (x : LatticeFiltration L) : (restrictInterval b a x).firstMoment = coneInner (indicatorFiltration a) x - coneInner (indicatorFiltration b) x := IndicatorProof.firstMoment_restrictInterval x

theorem integral_excess_le_box {x y : LatticeFiltration L} (h : ∀ a, 0 ≤ coneInner (indicatorFiltration (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.distribution ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).distribution := IndicatorProof.integral_excess_le_box h c

end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
