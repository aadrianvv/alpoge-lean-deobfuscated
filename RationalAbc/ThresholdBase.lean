import RationalAbc.ProfileBase
import RationalAbc.ThresholdSplit

/-!
# Using the active formula in the pair estimate

To transport the split out of an auxiliary cone it suffices to match
the two norms and the distance of the input and output. The polar
pairing then agrees, hence so does the distance to any multiple of
the input. In particular no global map on the two cones is needed.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {X Z : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
  [MetricSpace Z] [MetricCone Z] [HadamardSpace Z] {p k : ℕ} {γ : ℝ → ℝ≥0}
  {a h : X} {a' h' : Z}

-- Project 11 · P.M52519 · lines 121–141
theorem HasProfileSplit.transport (model : HasProfileSplit p k γ a' h')
    (ha : coneNorm a = coneNorm a') (hh : coneNorm h = coneNorm h') (hd : dist h a = dist h' a') :
    HasProfileSplit p k γ a h := by
  have inner : coneInner h a = coneInner h' a' := by rw [coneInner, coneInner, ha, hh, hd]
  have scaled : dist h ((k : ℝ≥0) • a) = dist h' ((k : ℝ≥0) • a') := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_eq, dist_sq_eq, coneNorm_smul, coneNorm_smul, coneInner_smul_right, coneInner_smul_right,
      ha, hh, inner]
  obtain ⟨R, m, c, plane, z, base, hx, hy, d, split⟩ := model
  exact ⟨R, m, c, plane, z, base, by rw [ha, hx], by rw [hh, hy], scaled.trans d, split⟩

variable [Fact p.Prime] {K Y : Type} [MetricSpace Y] [MetricCone Y]
  {u u' v v' : Z}

-- Project 11 · P.M47456 · lines 87–99
-- Project 11 · P.M52519 · lines 71–85
/-- The unscaled norms and distance are the remaining transport inputs.
The common directions must be compatible with all the profile points. -/
theorem HasProfileSplit.of_threshold (J : ProjectiveInterpolation K Z Y)
    (e : OnePoint (ZMod p) ↪ OnePoint K) (N : Finset (OnePoint (ZMod p)))
    (D : OnePoint (ZMod p) → ProfileDirection p Z) (s t : OnePoint (ZMod p))
    (hst : s ≠ t) (orth : OrthogonalDirections D)
    (four : J.FourPointProbe) (pair : J.PairFormula)
    (frames : ∀ I : Set ℝ, MeasurableSet I →
      ∃ F : IndicatorFrame D (I.indicator Real.toNNReal),
        J.ThreeNodeFixed e F.centered ∧ (3 ≤ N.card → J.ZeroAtThreshold e N s F))
    (hγ : ValidProfile p γ) (T : BaseDirections u u' v v') (θ : ℝ≥0)
    (hz : ∀ i, InBoth u u' v v' ((D i).point γ))
    (hu : ∀ i, coneInner ((D i).point γ) u = 0) (hv : ∀ i, coneInner ((D i).point γ) v = 0)
    (transport :
      let z := fun i => (D (invFun e i)).point γ ⊞₂ θ • (u ⊞₂ v)
      let b := J.interpolate (N.map e) z (e s)
      coneNorm a = coneNorm (z (e s)) ∧ coneNorm h = coneNorm b ∧ dist h a = dist b (z (e s))) :
    HasProfileSplit p N.card γ a h := by
  let r := fun i => (D (invFun e i)).point γ
  let z := fun i => r i ⊞₂ θ • (u ⊞₂ v)
  let b := J.interpolate (N.map e) z (e s)
  have hs : r (e s) = (D s).point γ := by simp only [r, leftInverse_invFun e.injective s]
  have split : HasProfileSplit p (N.map e).card γ (z (e s)) b := by
    refine HasProfileSplit.of_base J (N.map e) r (e s) T θ (D s) (D t) (orth hst) hγ hs
      (fun i => hz _) (fun i => hu _) (fun i => hv _) id rfl rfl rfl rfl rfl rfl ?_
    rw [Finset.card_map]
    exact J.split_of_threshold e N D s t hst orth four pair frames hγ
  rw [Finset.card_map] at split
  exact split.transport transport.1 transport.2.1 transport.2.2

end RationalAbcReading.Preliminary.Exchange
