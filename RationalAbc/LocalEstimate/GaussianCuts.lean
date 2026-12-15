import RationalAbc.LocalEstimate.FiltrationBounds
import RationalAbc.GaussianHeight

/-!
# How far can a Gaussian cut move?

Project 11, P.M72871. Reading of Alpöge–Anonymous–Claude.
For a filtration with law N(0,v), the value of the step at height b is
the Gaussian mass of [b,∞). Moving b by r changes this value by at most
r / √(2πv). Compare with another filtration at distance at most e by
inserting a shift of r in each direction. The resulting lattice distance
is at most 2(e/r)² + 2r / √(2πv).

The final application needs only a reduction preserving filtration steps.
The existence of such a global reduction is a separate question.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open scoped NNReal


namespace GaussianCuts
open LinearSystems ValuedLattice

open MeasureTheory ProbabilityTheory Set
open RationalAbcReading.Preliminary.GaussianHeight (tailProbability)

/-- Keep the part of the arithmetic model used in P.M99433:111–115.
Applying red to each step of a global filtration gives a filtration. -/
structure StepReduction where
  globalSpace : Type
  [globalLattice : CompleteValuedLattice globalSpace]
  space : Nat.Primes → Type
  [localLattice : ∀ P, CompleteValuedLattice (space P)]
  red : ∀ P, globalSpace → space P
  valid : ∀ P (y : LatticeFiltration globalSpace), IsFiltration (fun b => red P (y.step b))

attribute [instance] StepReduction.globalLattice StepReduction.localLattice

def StepReduction.reduce (A : StepReduction) (P : Nat.Primes)
    (y : LatticeFiltration A.globalSpace) : LatticeFiltration (A.space P) :=
  LatticeFiltration.ofLaws _ (A.valid P y)

-- Project 11, P.M99433:99–115
def TailLipschitz : Prop := ∀ (d b b' : ℝ), 0 < d →
  |tailProbability d b - tailProbability d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def GaussianStep : Prop := ∀ (L : Type) [CompleteValuedLattice L] (y : LatticeFiltration L) (v : ℝ≥0), 0 < v →
  y.distribution = ProbabilityTheory.gaussianReal 0 v →
    ∀ c : ℝ, val (y.step c) = tailProbability (Real.sqrt v) c

def GaussianCutBound : Prop :=
  ∀ (L : Type) [CompleteValuedLattice L] (x w : LatticeFiltration L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
    w.distribution = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
    latticeDistance (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def ReducedCutBound : Prop :=
  ∀ (A : StepReduction) (P : Nat.Primes) (y : LatticeFiltration A.globalSpace) (w : LatticeFiltration (A.space P)) (v : ℝ≥0) (e r b : ℝ),
    0 < v → 0 < r → w.distribution = ProbabilityTheory.gaussianReal 0 v →
    dist (A.reduce P y) w ≤ e →
    latticeDistance (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

-- Project 11, P.M72871:15–96

private theorem gaussian_interval_bound (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem tail_difference_of_le {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |tailProbability d b - tailProbability d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have tail_set : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have ordered : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici ordered]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : tailProbability d b - tailProbability d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [tailProbability, tail_set, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 ordered)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussian_interval_bound _ _)).trans (le_of_eq ?_)
  field_simp

theorem tail_lipschitz : TailLipschitz := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact tail_difference_of_le hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact tail_difference_of_le hd h

theorem gaussian_step : GaussianStep := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← LatticeFiltration.distribution_Ici, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    tailProbability]
  rfl

theorem gaussian_cut_bound : GaussianCutBound := by
  intro L _ x w v e r b hv hr law hd
  have hscale : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have step_value := gaussian_step L w v hv law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  -- Move one cut within the Gaussian filtration.
  have shift_cost : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), step_value, step_value, e1]
    have h := tail_lipschitz (Real.sqrt v) (a - r) a hscale
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  -- Across two filtrations pay a squared error for a shift of size r.
  have cross_cost : ∀ (p q : LatticeFiltration L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := LatticeFiltration.sq_shift_mul_rel_le_dist_sq p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (rel_triangle _ (w.step (b - r)) _).trans (add_le_add (cross_cost x w b hd) (shift_cost b))
  have t := rel_triangle (w.step b) (w.step (b + r)) (x.step b)
  have c2 := cross_cost w x (b + r) (by rwa [dist_comm])
  have g2 := shift_cost (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [distance_eq_sum, mul_div_assoc]
  linarith

theorem reduced_cut_bound : ReducedCutBound :=
  fun A P y w v e r b hv hr law hd =>
    gaussian_cut_bound _ (A.reduce P y) w v e r b hv hr law hd

end GaussianCuts

end RationalAbcReading.LocalGeometry
