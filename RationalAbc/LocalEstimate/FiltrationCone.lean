import RationalAbc.LocalEstimate.FiltrationMetric
import RationalAbc.Lifts.ConePairing

/-!
# Real lattice filtrations form a Hadamard metric cone

P.M68411 expands the integral of a quadratic polynomial against the
joint measure of two filtrations. Squared distance is the sum of their
two self-pairings minus twice their mixed moment. Scaling the filtrations
by s and t multiplies the mixed moment by st.

In P.M68411, for finite-step x and y, half their filtration sum is a
midpoint witness. Superadditivity of the mixed moment in its second
argument supplies the inequality against every test filtration. The
finite-step filtrations are dense, and the filtration metric is complete.
The dense midpoint theorem therefore applies to the full space.

P.M44585 installs both instances using the scaling laws. Its zero is
the constant filtration at level 0. Two filtrations are opposite if
their doubled midpoint is zero. The family condition also requires
cancellation of each pair against every step indicator from either
member of every indexed pair, including its own.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M68411
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration.ConeConstruction
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_product (x y : LatticeFiltration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).integrable_mul (memLp_snd_jointMeasure x y)

theorem mixedMoment_self (x : LatticeFiltration L) : mixedMoment x x = ∫ a, a ^ 2 ∂x.distribution := by
  rw [mixedMoment, jointMeasure_self, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem mixedMoment_self_eq_integral_fst_sq (x y : LatticeFiltration L) : mixedMoment x x = ∫ p, p.1 ^ 2 ∂jointMeasure x y := by
  rw [mixedMoment_self, ← map_fst_jointMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem mixedMoment_self_eq_integral_snd_sq (x y : LatticeFiltration L) : mixedMoment y y = ∫ p, p.2 ^ 2 ∂jointMeasure x y := by
  rw [mixedMoment_self, ← map_snd_jointMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integral_quadratic (x y : LatticeFiltration L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂jointMeasure x y = α * mixedMoment x x + β * mixedMoment y y + γ * mixedMoment x y := by
  have h₁ := (memLp_fst_jointMeasure x y).integrable_sq.const_mul α
  have h₂ := (memLp_snd_jointMeasure x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (jointMeasure x y) := h₁.add h₂
  rw [integral_add h₃ ((integrable_product x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← mixedMoment_self_eq_integral_fst_sq, ← mixedMoment_self_eq_integral_snd_sq, ← mixedMoment]

theorem dist_sq_eq_mixedMoments (x y : LatticeFiltration L) : dist x y ^ 2 = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [dist_sq_eq_joint_integral]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y - 2 * mixedMoment x y := by rw [integral_quadratic]; ring

theorem mixedMoment_scale (s t : ℝ≥0) (x y : LatticeFiltration L) : mixedMoment (scale s x) (scale t y) = s * t * mixedMoment x y := by
  rw [mixedMoment, jointMeasure_scale, integral_map (by fun_prop) (by fun_prop), mixedMoment, ← integral_const_mul]
  congr 1; ext p; ring

theorem scale_one (x : LatticeFiltration L) : scale 1 x = x := by ext a; simp [step_scale]

theorem scale_zero (x : LatticeFiltration L) : scale 0 x = const 0 := by ext a; simp [step_scale]

theorem mixedMoment_scale_right (t : ℝ≥0) (x y : LatticeFiltration L) : mixedMoment x (scale t y) = t * mixedMoment x y := by
  simpa [scale_one] using mixedMoment_scale 1 t x y

theorem mixedMoment_const_zero (x : LatticeFiltration L) : mixedMoment x (const 0) = 0 := by
  simpa [scale_zero] using mixedMoment_scale_right 0 x x

theorem dist_const_zero_sq (x : LatticeFiltration L) : dist x (const 0) ^ 2 = mixedMoment x x := by
  rw [dist_sq_eq_mixedMoments, mixedMoment_const_zero, mixedMoment_const_zero]; ring

theorem mixedMoment_sum_self (x y : LatticeFiltration L) : mixedMoment (sumFiltration x y) (sumFiltration x y) = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by
  calc mixedMoment (sumFiltration x y) (sumFiltration x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [mixedMoment_self, distribution_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment y y + 2 * mixedMoment x y := by rw [integral_quadratic]; ring

theorem mixedMoment_sum_right (x y : LatticeFiltration L) : mixedMoment x (sumFiltration x y) = mixedMoment x x + mixedMoment x y := by
  calc mixedMoment x (sumFiltration x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂jointMeasure x y := by
        rw [mixedMoment, jointMeasure_sum_right, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixedMoment x x + mixedMoment x y := by rw [integral_quadratic]; ring

-- Use the midpoint bound on a dense set of endpoint pairs.
theorem hadamardSpace : HadamardSpace (LatticeFiltration L) := by
  have := filtrationMetric_complete (L := L)
  refine HadamardSpace.of_dense_midpoints dense_finite_step_range fun x hx y hy => ⟨scale (1 / 2) (sumFiltration x y), fun z _ => ?_⟩
  have hMoment := mixedMoment_add_le_sum z hx hy
  rw [dist_sq_eq_mixedMoments, dist_sq_eq_mixedMoments, dist_sq_eq_mixedMoments, dist_sq_eq_mixedMoments, mixedMoment_scale, mixedMoment_scale_right, mixedMoment_sum_self]
  push_cast
  linarith

theorem scale_mul (s t : ℝ≥0) (x : LatticeFiltration L) : scale (s * t) x = scale s (scale t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, scale_zero, scale_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, scale_zero, step_scale_of_ne_zero hs, step_const, step_const]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [step_scale_of_ne_zero (mul_ne_zero hs ht), step_scale_of_ne_zero hs, step_scale_of_ne_zero ht, NNReal.coe_mul, div_div]

theorem dist_scale (t : ℝ≥0) (x y : LatticeFiltration L) : dist (scale t x) (scale t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq_mixedMoments, dist_sq_eq_mixedMoments, mixedMoment_scale, mixedMoment_scale, mixedMoment_scale]
  ring

theorem dist_scale_ray (s t : ℝ≥0) (x : LatticeFiltration L) :
    dist (scale s x) (scale t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_const_zero_sq, dist_sq_eq_mixedMoments, mixedMoment_scale,
    mixedMoment_scale, mixedMoment_scale]
  ring

theorem dist_half_sum (x y : LatticeFiltration L) : dist x (scale (1 / 2) (sumFiltration x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq_mixedMoments, dist_sq_eq_mixedMoments, mixedMoment_scale, mixedMoment_scale_right,
    mixedMoment_sum_self, mixedMoment_sum_right]
  push_cast
  ring

end LatticeFiltration.ConeConstruction
end LinearSystems
end

-- Project 11 · P.M44585
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem hadamardSpace : HadamardSpace (LatticeFiltration L) := ConeConstruction.hadamardSpace

instance instHadamardSpace : HadamardSpace (LatticeFiltration L) := hadamardSpace

theorem scale_one (x : LatticeFiltration L) : scale 1 x = x := by ext a; simp [step_scale]

theorem scale_mul (s t : ℝ≥0) (x : LatticeFiltration L) : scale (s * t) x = scale s (scale t x) := ConeConstruction.scale_mul s t x

theorem scale_zero (x : LatticeFiltration L) : scale 0 x = const 0 := by ext a; simp [step_scale]

theorem dist_scale (t : ℝ≥0) (x y : LatticeFiltration L) : dist (scale t x) (scale t y) = t * dist x y := ConeConstruction.dist_scale t x y

theorem dist_scale_ray (s t : ℝ≥0) (x : LatticeFiltration L) :
    dist (scale s x) (scale t x) = |(s:ℝ) - t| * dist x (const 0) := ConeConstruction.dist_scale_ray s t x

instance instMetricCone : MetricCone (LatticeFiltration L) where
  zero := const 0
  smul := scale
  one_smul := scale_one
  mul_smul := scale_mul
  zero_smul' := scale_zero
  dist_smul := dist_scale
  dist_smul_ray := dist_scale_ray

theorem zero_eq_const : (0 : LatticeFiltration L) = const 0 := rfl

theorem smul_eq_scale (t : ℝ≥0) (x : LatticeFiltration L) : t • x = scale t x := rfl

theorem step_zero (a : ℝ) : (0 : LatticeFiltration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl

theorem step_smul_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : LatticeFiltration L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht

open MetricCone
def IsOpposite (x x' : LatticeFiltration L) : Prop := x ⊞₂ x' = 0

def CancelsOnIndicator (x x' : LatticeFiltration L) (S : L) : Prop := coneInner (indicatorFiltration S) x + coneInner (indicatorFiltration S) x' = 0

def CancelsOnSteps (x x' z : LatticeFiltration L) : Prop := ∀ a, CancelsOnIndicator x x' (z.step a)

/-- Each pair is opposite and cancels against all step indicators in the family. -/
structure OrthogonalPairs {J : Type} (x x' : J → LatticeFiltration L) : Prop where
  opposite : ∀ j, IsOpposite (x j) (x' j)
  cancels_on_steps : ∀ i j, CancelsOnSteps (x i) (x' i) (x j) ∧ CancelsOnSteps (x i) (x' i) (x' j)

end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
