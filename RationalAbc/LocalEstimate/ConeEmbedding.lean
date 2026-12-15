import RationalAbc.Lifts.ConePairing
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# An isometric cone embedding respects sums, pairings and scaling

P.M28515 starts with a subset of a real inner product space closed under
addition and nonnegative scaling. The map sends zero to zero and preserves
distances between points of that subset. Its cone norm therefore agrees
with the vector norm. Polarization recovers the inner product. The norm
and pairing test for a doubled midpoint identifies the image of a sum.
The squared distance formula then gives compatibility with scaling.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone

-- Project 11 · P.M28515
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace ConeEmbedding
theorem map_add_inner_smul {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [MetricCone X]
    [HadamardSpace X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (hv : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ coneInner (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v hv
  have hn : ∀ u ∈ C, coneNorm (f u) = ‖u‖ := fun u hu => by rw [coneNorm, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, coneInner (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [coneInner, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hv w hw
  have hb : coneNorm (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [coneNorm_box_sq, hn v hv, hn w hw, hi v hv w hw, norm_add_sq_real]; ring
  refine ⟨eq_box_of_coneNorm_le_of_coneInner (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (coneNorm_nonneg _)) (le_of_eq ?_), hi v hv w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v hv, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_eq, coneNorm_smul, coneInner_smul_right, hn _ (hC a v hv), hn v hv, hi _ (hC a v hv) v hv, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end ConeEmbedding

end LinearSystems

end RationalAbcReading.LocalGeometry
end
