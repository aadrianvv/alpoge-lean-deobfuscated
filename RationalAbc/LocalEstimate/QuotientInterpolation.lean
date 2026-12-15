import RationalAbc.InterpolationTransfer
import RationalAbc.LocalEstimate.QuotientMetric
import RationalAbc.LocalEstimate.FiltrationBounds

/-!
# Interpolation after a small quotient

The quotient by O replaces the step S by S ⊔ O. Its first moment
therefore loses exactly the pairing against the indicator of O.
The indicator has norm √(val O), so this loss is small. The key
order comparison puts the two outputs in the right order to convert
their moment gap into a squared distance on bounded filtrations.
Truncation then removes the bound.

The concrete construction supplies order preservation and a one-sided
comparison with the quotient. Here we state both inputs explicitly.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedLattice LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K A Y : Type} [CompleteValuedLattice A] [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
  (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A) (s : OnePoint K)

-- Project 11 · P.M34577 · lines 44–45
theorem inner_le_left (V : LatticeFiltration A) :
    ∑ v ∈ N, coneInner V (z v) ≤ coneInner V (J.interpolate N z s) := by
  simpa only [coneInner_comm V] using J.inner_le N z s V

-- Project 11 · P.M12300 · lines 62–64
/-- Testing with the two constant filtrations ±1 gives both inequalities. -/
theorem interpolate_firstMoment :
    (J.interpolate N z s).firstMoment = ∑ v ∈ N, (z v).firstMoment := by
  refine le_antisymm ?_ ?_
  · simpa only [coneInner_const, neg_one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      using J.inner_le_left N z s (const (-1))
  · simpa only [coneInner_const, one_mul] using J.inner_le_left N z s (const 1)

-- Project 11 · P.M83911 · lines 17–19
theorem indicator_of_pairing {V : LatticeFiltration A}
    (h : coneInner V (J.interpolate N z s) ≤ ∑ v ∈ N, coneInner V (z v)) (a : ℝ) :
    coneInner (indicatorFiltration (V.step a)) (J.interpolate N z s) ≤
      ∑ v ∈ N, coneInner (indicatorFiltration (V.step a)) (z v) :=
  indicator_bound_of_pairing N (fun _ => J.inner_le_left N z s _) (J.interpolate_firstMoment N z s) h a

-- Project 11 · P.M12300 · lines 69–72
def PreservesSteps : Prop :=
  ∀ (N : Finset (OnePoint K)) (x y : OnePoint K → LatticeFiltration A) (s : OnePoint K),
    (∀ v ∈ N, ∀ a, (x v).step a ≤ (y v).step a) →
      ∀ a, (J.interpolate N x s).step a ≤ (J.interpolate N y s).step a

-- Project 11 · P.M34577 · lines 68–70
-- The archive uses translation invariance. The first moment and norm bound
-- already force this special case by equality in the distance formula.
theorem interpolate_const (c : ℝ) :
    J.interpolate N (fun _ => const c) s = const (N.card * c) := by
  have norm := J.norm_le N (fun _ => const c) s
  rw [Finset.sum_const, nsmul_eq_mul] at norm
  have sq := pow_le_pow_left₀ (coneNorm_nonneg _) norm 2
  rw [mul_pow, ← coneInner_self (const c : LatticeFiltration A), coneInner_const,
    firstMoment_const] at sq
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [dist_comm, dist_sq_eq, ← coneInner_self (const _ : LatticeFiltration A),
    coneInner_const, coneInner_const, J.interpolate_firstMoment, Finset.sum_const,
    nsmul_eq_mul, firstMoment_const, firstMoment_const]
  linarith only [sq]

-- Project 11 · P.M34577 · lines 67–75
theorem interpolate_bounded (mono : J.PreservesSteps) {R : ℝ}
    (hz : ∀ v ∈ N, (z v).BoundedLevels R) :
    (J.interpolate N z s).BoundedLevels (N.card * R) := by
  refine boundedLevels_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← J.interpolate_const N s]
    exact mono N _ _ s (fun v hv => (boundedLevels_iff.1 (hz v hv)).1) a
  · rw [← J.interpolate_const N s]
    exact mono N _ _ s (fun v hv => (boundedLevels_iff.1 (hz v hv)).2) a

-- Project 11 · P.M34577 · lines 82–83
theorem quotient_bounded (O : A) {x : LatticeFiltration A} {R : ℝ} (hx : x.BoundedLevels R) :
    (restrictInterval O ⊤ x).BoundedLevels R where
  low a ha := Subtype.ext (by rw [coe_step_restrict, hx.low a ha, inf_top_eq, top_sup_eq]; rfl)
  high a ha := Subtype.ext (by rw [coe_step_restrict, hx.high a ha, inf_top_eq, bot_sup_eq]; rfl)

variable {Y' : A → Type} [∀ O, MetricSpace (Y' O)] [∀ O, MetricCone (Y' O)]
  (I : ∀ O : A, ProjectiveInterpolation K (LatticeFiltration (Set.Icc O ⊤)) (Y' O))

-- Project 11 · P.M34577 · lines 37–42, 80–82
/-- The special case of laxity used here compares with the exact projected
input. No equality between the two operations is assumed. -/
def QuotientOrder : Prop :=
  ∀ (N : Finset (OnePoint K)) (z : OnePoint K → LatticeFiltration A) (s : OnePoint K) (O : A) (a : ℝ),
    (restrictInterval O ⊤ (J.interpolate N z s)).step a ≤
      ((I O).interpolate N (fun v => restrictInterval O ⊤ (z v)) s).step a

-- Project 11 · P.M34577 · lines 77–96
theorem quotient_interpolate_sq (mono : J.PreservesSteps) (mono' : ∀ O, (I O).PreservesSteps)
    (lax : J.QuotientOrder I) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ v ∈ N, (z v).BoundedLevels R) (O : A) :
    dist (restrictInterval O ⊤ (J.interpolate N z s))
      ((I O).interpolate N (fun v => restrictInterval O ⊤ (z v)) s) ^ 2 ≤
        2 * (N.card * R) * (2 * ∑ v ∈ N, coneNorm (z v)) * √(val O) := by
  refine (dist_sq_le_moment_gap (quotient_bounded O (J.interpolate_bounded N z s mono hz))
    ((I O).interpolate_bounded N _ s (mono' O) fun v hv => quotient_bounded O (hz v hv))
    (lax N z s O)).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have bound (x : LatticeFiltration A) :
      |coneInner (indicatorFiltration O) x| ≤ √(val O) * coneNorm x := by
    rw [← coneNorm_indicator_sq, Real.sqrt_sq (coneNorm_nonneg _)]
    exact abs_coneInner_le _ _
  have h₁ : coneInner (indicatorFiltration O) (J.interpolate N z s) ≤
      √(val O) * ∑ v ∈ N, coneNorm (z v) :=
    (le_abs_self _).trans ((bound _).trans (mul_le_mul_of_nonneg_left (J.norm_le N z s) (Real.sqrt_nonneg _)))
  have h₂ : -∑ v ∈ N, coneInner (indicatorFiltration O) (z v) ≤
      √(val O) * ∑ v ∈ N, coneNorm (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (bound _)
  simp only [interpolate_firstMoment, firstMoment_restrictInterval, coneInner_indicator_top,
    Finset.sum_sub_distrib]
  linarith only [h₁, h₂]

-- Project 11 · P.M34577 · lines 98–103
theorem exists_truncate_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).truncate R) < ε := by
  have h := tendsto_finsetSum N fun v _ => dist_truncate_nat_tendsto_zero (z v)
  rw [Finset.sum_const_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

theorem quotient_contract (O : A) (x y : LatticeFiltration A) :
    dist (restrictInterval O ⊤ x) (restrictInterval O ⊤ y) ≤ dist x y := by
  simpa using (lipschitz_restrictInterval O ⊤).dist_le_mul x y

-- Project 11 · P.M83911 · lines 27–48
/-- The permissible quotient size depends on the input family and tolerance.
The truncation radius can be fixed before choosing the quotient. -/
theorem quotient_interpolate (mono : J.PreservesSteps) (mono' : ∀ O, (I O).PreservesSteps)
    (lax : J.QuotientOrder I) (four : J.FourPointProbe) (four' : ∀ O, (I O).FourPointProbe)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : A, val O ≤ δ →
      dist ((I O).interpolate N (fun v => restrictInterval O ⊤ (z v)) s)
        (restrictInterval O ⊤ (J.interpolate N z s)) ≤ ε := by
  obtain ⟨R, tail⟩ := exists_truncate_sum N z (show 0 < ε / 4 by positivity)
  let w := fun v => (z v).truncate R
  let B : ℝ := 2 * (N.card * R) * (2 * ∑ v ∈ N, coneNorm (w v))
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => coneNorm_nonneg _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  let q := restrictInterval O ⊤
  have h₁ := ((I O).sharp_dist (four' O) N (fun v => q (z v)) (fun v => q (w v)) s).trans
    (Finset.sum_le_sum fun v _ => quotient_contract O (z v) (w v))
  have h₂ := (quotient_contract O _ _).trans (J.sharp_dist four N z w s)
  have h₃ : dist (q (J.interpolate N w s)) ((I O).interpolate N (fun v => q (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((J.quotient_interpolate_sq N w s I mono mono' lax R.coe_nonneg
        (fun v _ => boundedLevels_truncate (z v) R) O).trans ?_)
    have root : √(val O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    change B * √(val O) ≤ (ε / 2) ^ 2
    linarith only [root, Real.sqrt_nonneg (val O)]
  have h₄ := dist_triangle4 ((I O).interpolate N (fun v => q (z v)) s)
    ((I O).interpolate N (fun v => q (w v)) s) (q (J.interpolate N w s)) (q (J.interpolate N z s))
  rw [dist_comm] at h₂ h₃
  change ∑ v ∈ N, dist (z v) (w v) < ε / 4 at tail
  change dist (q _) (q _) ≤ _ at h₂
  linarith only [h₁, h₂, h₃, h₄, tail]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
