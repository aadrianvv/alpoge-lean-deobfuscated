import RationalAbc.CenteredLimit

/-!
# Three reference directions control the approximation

The integer model samples the filtration at mesh 1/Q, with a
half-unit correction before rounding. Each reference direction
therefore costs at most √mass/(2Q) in distance. At three nodes and
unit weight, the scalar response has gain one and selects the input
direction. Both families can be recovered from these three values,
so the sharp distance estimate costs at most three such errors.

This step assumes the integer models with their exact interpolation
laws, compatible backgrounds and the three sampled flags.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.LinearSystems.LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open ProjectiveScore

-- Project 11 · P.M93192 · lines 70–84
theorem half_mesh_error {A : Type*} [CompleteValuedLattice A] {x w : LatticeFiltration A}
    {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) :
    dist (Q⁻¹ • w) x ≤ 1 / 2 * √(totalValue A) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [step_smul_of_ne_zero (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine dist_le_of_le_shift (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, step_translate]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [step_translate, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type}
  [MetricSpace Z] [MetricCone Z] [HadamardSpace Z] [MetricSpace Y] [MetricCone Y]
  {J : ProjectiveInterpolation K Z Y} {e : OnePoint (ZMod p) ↪ OnePoint K}

-- Project 11 · P.M93192 · lines 93–107
/-- This also works for the rescaled model by applying the same
argument to the rescaled transfer law. -/
theorem TransferLaw.three_fixed {L : OnePoint K → Z} {B : Set Z}
    (law : J.TransferLaw e L B) (zero : (0 : Z) ∈ B)
    {T : Finset (OnePoint (ZMod p))} (card : T.card = 3) (s : OnePoint (ZMod p)) :
    J.interpolate (T.map e) L (e s) = L (e s) := by
  obtain ⟨gain_eq, line⟩ := (response T).active 1 (by norm_num [card]) le_rfl
  have one : (response T).gain 1 = 1 := NNReal.eq (by rw [gain_eq, card]; norm_num)
  have vanish : J.interpolate (T.map e) (fun _ => 0) (e s) = 0 := by
    apply dist_eq_zero.mp
    change coneNorm _ = 0
    exact le_antisymm ((J.norm_le _ _ _).trans (by simp [coneNorm_zero])) (coneNorm_nonneg _)
  have eq := law.fibre T (fun _ => 0) (fun _ _ => zero) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show limitingGain T (fun _ => 1) = 1 from one,
    show limitingMap T (fun _ => 1) = id from line (one_pos.trans_eq one.symm), vanish] at eq
  simpa only [one_smul, box_zero, id_eq] using eq

-- Project 11 · P.M93192 · lines 109–128
-- Project 11 · P.M35418 · lines 19–36
theorem TransferLaw.of_reference_steps {A : Type} [CompleteValuedLattice A]
    {I : ProjectiveInterpolation K (LatticeFiltration A) Y}
    {L : OnePoint K → LatticeFiltration A} {B : Set (LatticeFiltration A)}
    (four : I.FourPointProbe) (T : Finset (OnePoint (ZMod p))) (card : T.card = 3)
    (fixed : ∀ s, I.interpolate (T.map e) L (e s) = L (e s))
    (supply : ∀ j : ℕ, ∃ (S : OnePoint K → LatticeFiltration A) (W : Set (LatticeFiltration A)),
      I.TransferLaw e S W ∧ (0 : LatticeFiltration A) ∈ W ∧ B ⊆ W ∧
      ∀ v ∈ T.map e, ∀ a, (S v).step a = (L v).step ((⌈a - 1 / 2⌉ : ℤ) / (p : ℝ) ^ j)) :
    I.TransferLaw e L B := by
  refine TransferLaw.of_scaled_families four (totalValue A) fun j => ?_
  obtain ⟨S, W, law, zero, sub, steps⟩ := supply j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have close : ∀ v ∈ T.map e,
      dist (((p : ℝ≥0) ^ j)⁻¹ • S v) (L v) ≤ 1 / 2 * √(totalValue A) / (p : ℝ) ^ j := by
    intro v hv
    refine (half_mesh_error pos fun a => ?_).trans_eq (by simp)
    simpa using steps v hv a
  refine ⟨S, W, law, sub, fun s => ?_⟩
  rw [← (law.rescale j).three_fixed zero card s, ← fixed s]
  refine (I.sharp_dist four _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ close).trans_eq ?_)
  rw [Finset.card_map, card, nsmul_eq_mul]
  push_cast
  ring

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
