import RationalAbc.ProjectiveInterpolation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity from the supporting inequalities

Testing the two optimizers against each other makes the costs
cancel. Each change of node data costs at most the node distance
times the optimizer norm. Summing gives a bound for the square
of the output distance and hence continuity.

The source uses a sharper Lipschitz estimate in P.M12300 lines 51–53.
For the approximation step of P.M98009 lines 115–140, continuity is
enough and follows directly from the laws of ProjectiveInterpolation.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K X Y : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K X Y)
  (N : Finset (OnePoint K)) (s : OnePoint K)

include s in
private theorem comparison (z w : OnePoint K → X) :
    coneNorm (J.sectionOf N z) ^ 2 - coneInner (J.sectionOf N z) (J.sectionOf N w) ≤
      (∑ v ∈ N, dist (z v) (w v)) * ∑ v ∈ N, coneNorm (z v) := by
  have cost := J.supports N w _ (J.finite N z)
  have step := Finset.sum_le_sum (s := N) fun v _ => J.probe_sub v (z v) (w v) (J.sectionOf N z)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at step
  have bound := J.norm_le N z s
  rw [interpolate, J.eval_norm] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound
    (Finset.sum_nonneg (s := N) (f := fun v => dist (z v) (w v)) fun _ _ => dist_nonneg))
  linarith only [step, cost, J.attains N z]

-- Project 11 · P.M12300 · lines 51–58
theorem dist_sq_le (z w : OnePoint K → X) :
    dist (J.interpolate N z s) (J.interpolate N w s) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (w v)) * ((∑ v ∈ N, coneNorm (z v)) + ∑ v ∈ N, coneNorm (w v)) := by
  have hz := J.comparison N s z w
  have hw := J.comparison N s w z
  have hd : (∑ v ∈ N, dist (w v) (z v)) = ∑ v ∈ N, dist (z v) (w v) :=
    Finset.sum_congr rfl fun _ _ => dist_comm _ _
  rw [hd, coneInner_comm (J.sectionOf N w) (J.sectionOf N z)] at hw
  rw [interpolate, interpolate, dist_sq_eq, J.eval_norm, J.eval_norm, mul_add]
  linarith only [hz, hw, J.eval_inner s (J.sectionOf N z) (J.sectionOf N w)]

-- Project 11 · P.M98009 · lines 125–140
theorem tendsto_interpolate {ι : Type} {F : Filter ι} {z : OnePoint K → X} {w : ι → OnePoint K → X}
    (h : ∀ v ∈ N, Tendsto (fun i => w i v) F (𝓝 (z v))) :
    Tendsto (fun i => J.interpolate N (w i) s) F (𝓝 (J.interpolate N z s)) := by
  have hd : Tendsto (fun i => ∑ v ∈ N, dist (w i v) (z v)) F (𝓝 0) := by
    simpa using tendsto_finsetSum N fun v hv => tendsto_iff_dist_tendsto_zero.1 (h v hv)
  have hn : Tendsto (fun i => ∑ v ∈ N, coneNorm (w i v)) F (𝓝 (∑ v ∈ N, coneNorm (z v))) :=
    tendsto_finsetSum N fun v hv => (h v hv).dist tendsto_const_nhds
  have bound := (hd.mul (hn.add_const (∑ v ∈ N, coneNorm (z v)))).sqrt
  rw [zero_mul, Real.sqrt_zero] at bound
  exact tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds bound (fun _ => dist_nonneg) fun i => Real.le_sqrt_of_sq_le (J.dist_sq_le N s (w i) z))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
