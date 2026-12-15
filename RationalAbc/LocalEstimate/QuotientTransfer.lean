import RationalAbc.LocalEstimate.QuotientInterpolation

/-!
# Recovering the fibre formula from small quotients

A filtration may have no global bound on its levels. We can still check
the desired interpolation identity in a sequence of quotient lattices.
The cost of making the comparison is the loss of distance, two errors
in commuting interpolation with restriction, and the errors for the
doubled midpoint at the inputs and at the output. Each cost tends to zero.

This file proves the limit argument. Constructing the small quotients
with a bounded model of the given family remains a separate input.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open ValuedLattice LatticeFiltration QuotientMetric
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open ProjectiveScore

variable {A : Type} [CompleteValuedLattice A]

-- Project 11 · P.M66984 · lines 140–145
theorem quotient_zero (O : A) : restrictInterval O ⊤ (0 : LatticeFiltration A) = 0 := by
  refine LatticeFiltration.ext (funext fun a => Subtype.ext ?_)
  rw [coe_step_restrict, step_zero, step_zero]
  split_ifs <;> simp only [inf_top_eq, top_sup_eq, bot_sup_eq] <;> rfl

theorem quotient_smul (O : A) (c : ℝ≥0) (x : LatticeFiltration A) :
    restrictInterval O ⊤ (c • x) = c • restrictInterval O ⊤ x := by
  by_cases hc : c = 0
  · rw [hc, MetricCone.zero_smul', MetricCone.zero_smul', quotient_zero]
  refine LatticeFiltration.ext (funext fun a => Subtype.ext ?_)
  rw [coe_step_restrict, step_smul_of_ne_zero hc, step_smul_of_ne_zero hc, coe_step_restrict]

-- Project 11 · P.M66984 · lines 146–154
theorem quotient_box (x y : LatticeFiltration A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ O : A, val O ≤ δ →
      dist (restrictInterval O ⊤ (x ⊞₂ y)) (restrictInterval O ⊤ x ⊞₂ restrictInterval O ⊤ y) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := dist_le_quotient_add x y (ε := ε ^ 2 / (2 * dist x y + 1)) (by positivity)
  refine ⟨δ, hδ, fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (box_defect_sq_le (quotient_contract O) (quotient_smul O) x y).trans ?_
  have loss := h O hO
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at loss
  have short := sub_nonneg.2 (quotient_contract O x y)
  nlinarith [mul_nonneg short short]

-- Project 11 · P.M34042 · lines 25–31
private theorem quotient_small {O : ℕ → A} (hO : Tendsto (fun n => val (O n)) atTop (𝓝 0))
    {F : A → ℝ} (nonneg : ∀ T, 0 ≤ F T)
    (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ T, val T ≤ δ → F T ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (nonneg _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

-- Project 11 · P.M34042 · lines 52–55
private theorem quotient_loss {O : ℕ → A} (hO : Tendsto (fun n => val (O n)) atTop (𝓝 0))
    (x y : LatticeFiltration A) :
    Tendsto (fun n => dist x y - dist (restrictInterval (O n) ⊤ x) (restrictInterval (O n) ⊤ y))
      atTop (𝓝 0) :=
  quotient_small hO (F := fun T => dist x y - dist (restrictInterval T ⊤ x) (restrictInterval T ⊤ y))
    (fun T => sub_nonneg.2 (quotient_contract T x y)) fun hε => by
      simpa only [sub_le_iff_le_add'] using dist_le_quotient_add x y hε

/-- Polarization recovers pairings from the three distances. This is
also enough to pass the cancellation clause to the limit. -/
theorem quotient_pairing_limit {O : ℕ → A} (hO : Tendsto (fun n => val (O n)) atTop (𝓝 0))
    (x y : LatticeFiltration A) :
    Tendsto (fun n => coneInner (restrictInterval (O n) ⊤ x) (restrictInterval (O n) ⊤ y))
      atTop (𝓝 (coneInner x y)) := by
  have d (u v : LatticeFiltration A) :
      Tendsto (fun n => dist (restrictInterval (O n) ⊤ u) (restrictInterval (O n) ⊤ v))
        atTop (𝓝 (dist u v)) := by
    simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := dist u v)).sub (quotient_loss hO u v)
  simp only [coneInner, coneNorm]
  simpa only [quotient_zero] using
    ((((d x 0).pow 2).add ((d y 0).pow 2)).sub ((d x y).pow 2)).div_const 2

variable {K Y : Type} [MetricSpace Y] [MetricCone Y]
  {Y' : A → Type} [∀ O, MetricSpace (Y' O)] [∀ O, MetricCone (Y' O)]
  (J : ProjectiveInterpolation K (LatticeFiltration A) Y)
  (I : ∀ O : A, ProjectiveInterpolation K (LatticeFiltration (Set.Icc O ⊤)) (Y' O))
  (mono : J.PreservesSteps) (mono' : ∀ O, (I O).PreservesSteps)
  (lax : J.QuotientOrder I) (four : J.FourPointProbe) (four' : ∀ O, (I O).FourPointProbe)

include mono mono' lax four four'

-- Project 11 · P.M34042 · lines 42–77
/-- Take u to be the weighted direction at each node and x the direction
at the selected node, scaled by the limiting gain. Only these particular
values must satisfy the formula in each quotient. -/
theorem interpolate_eq_of_quotients {O : ℕ → A} (hO : Tendsto (fun n => val (O n)) atTop (𝓝 0))
    (N : Finset (OnePoint K)) (u y : OnePoint K → LatticeFiltration A) (x : LatticeFiltration A)
    (t : OnePoint K)
    (quot : ∀ n, (I (O n)).interpolate N
        (fun v => restrictInterval (O n) ⊤ (u v) ⊞₂ restrictInterval (O n) ⊤ (y v)) t =
      restrictInterval (O n) ⊤ x ⊞₂ (I (O n)).interpolate N (fun v => restrictInterval (O n) ⊤ (y v)) t) :
    J.interpolate N (fun v => u v ⊞₂ y v) t = x ⊞₂ J.interpolate N y t := by
  let z := fun v => u v ⊞₂ y v
  have e₀ := quotient_loss hO (J.interpolate N z t) (x ⊞₂ J.interpolate N y t)
  have e₁ := quotient_small hO (fun _ => dist_nonneg) (J.quotient_interpolate N z t I mono mono' lax four four')
  have e₂ := tendsto_finsetSum N fun v _ =>
    quotient_small hO (fun _ => dist_nonneg) (quotient_box (u v) (y v))
  have e₃ := quotient_small hO (fun _ => dist_nonneg) (J.quotient_interpolate N y t I mono mono' lax four four')
  have e₄ := quotient_small hO (fun _ => dist_nonneg) (quotient_box x (J.interpolate N y t))
  have errors := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at errors
  refine dist_le_zero.1 (ge_of_tendsto' errors fun n => ?_)
  let q := restrictInterval (O n) ⊤
  let b := (I (O n)).interpolate N (fun v => q (y v)) t
  let a := (I (O n)).interpolate N (fun v => q (z v)) t
  have inputs := (I (O n)).sharp_dist (four' _) N (fun v => q (z v))
    (fun v => q (u v) ⊞₂ q (y v)) t
  rw [show (I (O n)).interpolate N (fun v => q (u v) ⊞₂ q (y v)) t = q x ⊞₂ b from quot n] at inputs
  have background := dist_box_le (q x) b (q x) (q (J.interpolate N y t))
  rw [dist_self, zero_add] at background
  have t₁ := dist_triangle_left (q (J.interpolate N z t)) (q (x ⊞₂ J.interpolate N y t)) a
  have t₂ := dist_triangle_right a (q (x ⊞₂ J.interpolate N y t)) (q x ⊞₂ q (J.interpolate N y t))
  have t₃ := dist_triangle a (q x ⊞₂ b) (q x ⊞₂ q (J.interpolate N y t))
  dsimp only [z, q, a, b] at inputs background t₁ t₂ t₃ ⊢
  linarith only [inputs, background, t₁, t₂, t₃]

-- Project 11 · P.M34042 · lines 18–23, 33–47
/-- The archive produces bounded models on arbitrarily small quotients.
Here the input is their transfer law on the projected family. In addition
to the fibre equality we carry cancellation through the same sequence. -/
theorem transfer_of_quotients {p : ℕ} [Fact p.Prime] (e : OnePoint (ZMod p) ↪ OnePoint K)
    (L : OnePoint K → LatticeFiltration A) (B : Set (LatticeFiltration A))
    (small : ∀ ε > 0, ∃ O : A, val O ≤ ε ∧
      (I O).TransferLaw e (fun v => restrictInterval O ⊤ (L v)) (restrictInterval O ⊤ '' B)) :
    J.TransferLaw e L B := by
  choose O short laws using fun n : ℕ => small _ (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => val (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => CompleteValuedLattice.val_nonneg _) short tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro N y hy ω w hw s
    refine J.interpolate_eq_of_quotients I mono mono' lax four four' hO (N.map e)
      (fun v => w v • L v) y (limitingGain N ω • L (e (limitingMap N ω s))) (e s) ?_
    intro n
    simp only [quotient_smul]
    exact (laws n).fibre N (fun v => restrictInterval (O n) ⊤ (y v))
      (fun v hv => ⟨_, hy v hv, rfl⟩) ω w hw s
  · intro y hy s t hst
    have lim := (quotient_pairing_limit hO y (L (e s))).add (quotient_pairing_limit hO y (L (e t)))
    refine tendsto_nhds_unique_of_eventuallyEq lim (tendsto_const_nhds (x := 0)) ?_
    exact Filter.Eventually.of_forall fun n => (laws n).cancels (restrictInterval (O n) ⊤ y)
      ⟨y, hy, rfl⟩ s t hst

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
