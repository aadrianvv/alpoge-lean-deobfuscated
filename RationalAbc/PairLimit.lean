import RationalAbc.SharpProbe
import RationalAbc.LocalEstimate.FiltrationApproximation

/-!
# Interpolation at two nodes

At an integer stage a product construction only tests levels of
the form R − j. Rounding each level up gives all real tests. They
put the filtration sum below the answer. Equality of first moments
then leaves no room for a strict increase.

The two-node formula persists under a common rescaling and passage
to a limit. Its application to opposite inputs is the pair hypothesis
of the sharp probe argument.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {L : Type} [CompleteValuedLattice L]

-- Project 11 · P.M75980 · lines 22–23
/-- Integer jumps, with the nontrivial levels between −R and R. -/
def IntegralLevels (x : LatticeFiltration L) (R : ℕ) : Prop :=
  (∀ a, x.step a = x.step (⌈a⌉ : ℤ)) ∧ x.step (-R) = ⊤ ∧ x.step (R + 1) = ⊥

-- Project 11 · P.M88110 · lines 69–70, 83–98
/-- The input inequality is the product construction on integral levels
after identifying the output step as in P.M07097, lines 31–32. -/
theorem step_of_offsets {k : ℕ} (x : Fin k → LatticeFiltration L)
    (R : Fin k → ℕ) (hx : ∀ v, IntegralLevels (x v) (R v))
    (y : LatticeFiltration L)
    (products : ∀ j : Fin k → ℕ,
      (⨅ v, (x v).step (R v - j v)) ≤ y.step (∑ v, (R v - j v : ℝ)))
    (a : Fin k → ℝ) :
    (⨅ v, (x v).step (a v)) ≤ y.step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ R v
  · choose j hj using fun v => Int.le.dest (h v)
    have eq : ∀ v, (R v - j v : ℝ) = ⌈a v⌉ := fun v => by
      exact_mod_cast sub_eq_of_eq_add (hj v).symm
    refine le_trans ?_ (y.anti (show ∑ v, a v ≤ ∑ v, (R v - j v : ℝ) from
      Finset.sum_le_sum fun v _ => (Int.le_ceil (a v)).trans_eq (eq v).symm))
    exact (iInf_mono fun v => by rw [eq v, ← (hx v).1]).trans (products j)
  · obtain ⟨v, above⟩ := not_forall.1 h
    have le : (R v + 1 : ℝ) ≤ ⌈a v⌉ := by
      exact_mod_cast Int.add_one_le_iff.2 (not_le.1 above)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(hx v).1]
    exact ((x v).anti le).trans (hx v).2.2.le

-- Project 11 · P.M07097 · lines 51–55, 188–192
-- Project 11 · P.M65294 · lines 120–121
/-- Hermite dimension counting supplies the first moment identity.
Only its upper bound is needed for the reverse inequality. -/
theorem pair_at_stage (x : Fin 2 → LatticeFiltration L)
    (R : Fin 2 → ℕ) (hx : ∀ v, IntegralLevels (x v) (R v))
    (y : LatticeFiltration L)
    (products : ∀ j : Fin 2 → ℕ,
      (⨅ v, (x v).step (R v - j v)) ≤ y.step (∑ v, (R v - j v : ℝ)))
    (moment : y.firstMoment ≤ ∑ v, (x v).firstMoment) :
    y = x 0 ⊞₂ x 1 := by
  refine (LatticeFiltration.box_eq_of_steps_and_firstMoment
    (fun a b => ?_) (by rwa [Fin.sum_univ_two] at moment)).symm
  have bound := step_of_offsets x R hx y products ![a, b]
  rw [Fin.sum_univ_two] at bound
  exact (le_iInf (α := L) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans bound

-- Project 11 · P.M67548 · lines 84–87
/-- The unscaled output is constrained only by the discrete tests
and first moment, independently at each stage. -/
theorem pair_limit (x : ℕ → Fin 2 → LatticeFiltration L) (y : ℕ → LatticeFiltration L)
    (R : ℕ → Fin 2 → ℕ) (scale : ℕ → ℝ≥0)
    (hx : ∀ f v, IntegralLevels (x f v) (R f v))
    (products : ∀ f (j : Fin 2 → ℕ),
      (⨅ v, (x f v).step (R f v - j v)) ≤ (y f).step (∑ v, (R f v - j v : ℝ)))
    (moment : ∀ f, (y f).firstMoment ≤ ∑ v, (x f v).firstMoment)
    {z : Fin 2 → LatticeFiltration L} {w : LatticeFiltration L}
    (inputs : ∀ i, Tendsto (fun f => scale f • x f i) atTop (𝓝 (z i)))
    (output : Tendsto (fun f => scale f • y f) atTop (𝓝 w)) :
    w = z 0 ⊞₂ z 1 := by
  refine tendsto_nhds_unique output (((continuous_box.tendsto (z 0, z 1)).comp
    ((inputs 0).prodMk_nhds (inputs 1))).congr fun f => ?_)
  change scale f • x f 0 ⊞₂ scale f • x f 1 = scale f • y f
  rw [pair_at_stage _ _ (hx f) _ (products f) (moment f), smul_box]

variable {K Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration L) Y)

-- Project 11 · P.M12300 · lines 76–79
/-- Apply the two-node limit to the enumeration of a set of size two.
The stage data may depend on both prescribed values and the evaluation point. -/
def HasPairStages : Prop :=
  ∀ (T : Finset (OnePoint K)) (nd : Fin 2 ↪ OnePoint K),
      (∀ v, v ∈ T ↔ v ∈ Set.range nd) → ∀ (z : OnePoint K → LatticeFiltration L) (u : OnePoint K),
      ∃ (x : ℕ → Fin 2 → LatticeFiltration L) (y : ℕ → LatticeFiltration L)
        (R : ℕ → Fin 2 → ℕ) (scale : ℕ → ℝ≥0),
        (∀ f v, IntegralLevels (x f v) (R f v)) ∧
        (∀ f (j : Fin 2 → ℕ), (⨅ v, (x f v).step (R f v - j v)) ≤
          (y f).step (∑ v, (R f v - j v : ℝ))) ∧
        (∀ f, (y f).firstMoment ≤ ∑ v, (x f v).firstMoment) ∧
        (∀ i, Tendsto (fun f => scale f • x f i) atTop (𝓝 (z (nd i)))) ∧
        Tendsto (fun f => scale f • y f) atTop (𝓝 (J.interpolate T z u))

theorem interpolate_pair (stages : J.HasPairStages)
    [DecidableEq (OnePoint K)] {a b : OnePoint K} (hab : a ≠ b)
    (z : OnePoint K → LatticeFiltration L) (u : OnePoint K) :
    J.interpolate {a, b} z u = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j eq => by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨x, y, R, scale, hx, products, moment, inputs, output⟩ :=
    stages {a, b} ⟨_, inj⟩ (fun v => by simp [eq_comm, or_comm]) z u
  exact pair_limit x y R scale hx products moment
    (z := fun i => z (![a, b] i)) inputs output

theorem pair_formula_of_stages (stages : J.HasPairStages) : J.PairFormula := by
  classical
  intro T card z opposite u
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp card
  exact (J.interpolate_pair stages hab z u).trans (opposite a (by simp) b (by simp) hab)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
