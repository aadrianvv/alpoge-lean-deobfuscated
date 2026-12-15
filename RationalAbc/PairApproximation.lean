import RationalAbc.PairLimit

/-!
# The actual approximation sequence for two nodes

At stage f, magnify the levels by q^f, truncate at f q^f and
round the filtration to integer levels. On dividing back by q^f,
the rounding error is at most the square root of the total value
divided by q^f. Truncation contributes just the tail beyond f.

For two nodes the finite product test and the moment bound already
force the normalized output to converge. It suffices to identify the
interpolant with the archive's limit, without a separate Cauchy proof.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.LinearSystems.LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {L : Type} [CompleteValuedLattice L]

-- Project 11 · P.M75980 · line 24
def clipRound (R : ℕ) (x : LatticeFiltration L) : LatticeFiltration L :=
  (x.truncate R).discretize 1 0 one_pos

-- Project 11 · P.M19127 · lines 80–86
theorem integral_clipRound (R : ℕ) (x : LatticeFiltration L) :
    IntegralLevels (clipRound R x) R := by
  have step : ∀ a, (clipRound R x).step a = (x.truncate R).step (⌈a⌉ : ℤ) :=
    fun a => by simp [clipRound]
  have range := boundedLevels_truncate x R
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)

-- Project 11 · P.M02811 · lines 34–40
def integerInput (q f : ℕ) (x : LatticeFiltration L) : LatticeFiltration L :=
  clipRound (f * q ^ f) ((q : ℝ≥0) ^ f • x)

def scaledInput (q f : ℕ) (x : LatticeFiltration L) : LatticeFiltration L :=
  ((q : ℝ≥0) ^ f)⁻¹ • integerInput q f x

-- Project 11 · P.M02811 · lines 48–55
theorem scaledInput_error {q : ℕ} (hq : 1 < q) (f : ℕ) (x : LatticeFiltration L) :
    dist x (scaledInput q f x) ≤ √(totalValue L) / (q : ℝ) ^ f + dist x (x.truncate f) := by
  have h : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  have clip : ((q : ℝ≥0) ^ f • x).truncate (f * q ^ f : ℕ) =
      (q : ℝ≥0) ^ f • x.truncate f := by
    ext a
    rw [step_truncate, step_smul_of_ne_zero h.ne', step_smul_of_ne_zero h.ne', step_truncate]
    simp only [div_le_iff₀ (NNReal.coe_pos.2 h), neg_mul]
    push_cast
    rfl
  have rounding : dist (x.truncate f) (scaledInput q f x) ≤ √(totalValue L) / (q : ℝ) ^ f := by
    have cancel : ((q : ℝ≥0) ^ f)⁻¹ • ((q : ℝ≥0) ^ f • x.truncate f) = x.truncate f := by
      rw [← mul_smul, inv_mul_cancel₀ h.ne', one_smul]
    rw [← cancel, scaledInput, MetricCone.dist_smul, integerInput, clipRound, clip,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((dist_discretize_le one_pos _).trans_eq (one_mul _)) (by positivity)
  exact (dist_triangle x (x.truncate f) _).trans ((add_le_add le_rfl rounding).trans_eq (add_comm _ _))

-- Project 11 · P.M02811 · lines 88–97
theorem scaledInput_tendsto {q : ℕ} (hq : 1 < q) (x : LatticeFiltration L) :
    Tendsto (fun f => scaledInput q f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (scaledInput_error hq f x)) ?_)
  have grow : Tendsto (fun f : ℕ => (q : ℝ) ^ f) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hq)
  simpa using (grow.const_div_atTop √(totalValue L)).add (dist_truncate_nat_tendsto_zero x)

variable {K Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation K (LatticeFiltration L) Y)

-- Project 11 · P.M02811 · lines 59–63, 127–135
-- Project 11 · P.M05663 · lines 53–61
-- Project 11 · P.M67548 · lines 84–87
/-- Here y is the unscaled finite output. Convergence of its rescalings
follows from the pair identity at each integer stage. The limit equation
in the hypothesis records which interpolation operator is in use. -/
theorem pair_stages_of_integer {q : ℕ} (hq : 1 < q)
    (finite : ∀ (T : Finset (OnePoint K)) (nd : Fin 2 ↪ OnePoint K),
      (∀ v, v ∈ T ↔ v ∈ Set.range nd) → ∀ (z : OnePoint K → LatticeFiltration L) (u : OnePoint K),
      ∃ y : ℕ → LatticeFiltration L,
        (∀ f (j : Fin 2 → ℕ),
          (⨅ v, (integerInput q f (z (nd v))).step (((f * q ^ f : ℕ) : ℝ) - j v)) ≤
            (y f).step (∑ v, (((f * q ^ f : ℕ) : ℝ) - j v : ℝ))) ∧
        (∀ f, (y f).firstMoment ≤ ∑ v, (integerInput q f (z (nd v))).firstMoment) ∧
        J.interpolate T z u = limUnder atTop (fun f => ((q : ℝ≥0) ^ f)⁻¹ • y f)) :
    J.HasPairStages := by
  intro T nd covers z u
  obtain ⟨y, products, moment, defn⟩ := finite T nd covers z u
  let x := fun (f : ℕ) (v : Fin 2) => integerInput q f (z (nd v))
  have hx : ∀ f v, IntegralLevels (x f v) (f * q ^ f) := fun _ _ => integral_clipRound _ _
  refine ⟨x, y, fun f _ => f * q ^ f, fun f => ((q : ℝ≥0) ^ f)⁻¹, hx, products, moment,
    fun i => scaledInput_tendsto hq (z (nd i)), ?_⟩
  have out : Tendsto (fun f => ((q : ℝ≥0) ^ f)⁻¹ • y f) atTop (𝓝 (z (nd 0) ⊞₂ z (nd 1))) := by
    refine ((continuous_box.tendsto (z (nd 0), z (nd 1))).comp
      ((scaledInput_tendsto hq (z (nd 0))).prodMk_nhds
        (scaledInput_tendsto hq (z (nd 1))))).congr fun f => ?_
    change scaledInput q f (z (nd 0)) ⊞₂ scaledInput q f (z (nd 1)) = ((q : ℝ≥0) ^ f)⁻¹ • y f
    rw [pair_at_stage (x f) _ (hx f) _ (products f) (moment f), smul_box]
    rfl
  rwa [defn, out.limUnder_eq]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
