import RationalAbc.SharpProbe
import RationalAbc.SliceGeometry

/-!
# Bounding the excess over the common axis

At the critical weight 2/k the centered part should vanish. Take this
single-weight statement on each slice as an input. The shift formula
gives the common axis at that weight. If kγ = 2χ + g, replacing the
critical data by the actual data moves each input by ‖D(g)‖/k.
Thus the output is at distance at most ‖D(g)‖ from the common axis.
A matching lower test against D(g) determines the point uniquely.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Function MeasureTheory RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type} [MetricSpace Z] [MetricCone Z] [HadamardSpace Z]
  [MetricSpace Y] [MetricCone Y] (J : ProjectiveInterpolation K Z Y)
  (e : OnePoint (ZMod p) ↪ OnePoint K) (N : Finset (OnePoint (ZMod p)))
  {D : OnePoint (ZMod p) → ProfileDirection p Z} (s t : OnePoint (ZMod p))
  {χ γ g : ℝ → ℝ≥0} (F : IndicatorFrame D χ)

-- Project 11 · P.M35418 · lines 46–51
-- Specialization to constant weights 2/k and zero background.
def ZeroAtThreshold : Prop :=
  J.interpolate (N.map e)
    (fun v => (2 / (N.card : ℝ≥0)) • F.centered (invFun e v)) (e s) = 0

-- Project 11 · P.M47207 · lines 31–35, 179–197
omit [Fact p.Prime] in
theorem profile_at_threshold (hk : 0 < N.card) (hχ : ValidProfile p χ)
    (zero : J.ZeroAtThreshold e N s F) :
    J.profileValue e N D s ((2 / (N.card : ℝ≥0)) • χ) = F.axis := by
  let a : ℝ≥0 := 2 / N.card
  let z := fun v => a • F.centered (invFun e v)
  have k : (N.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have eq : (N.card : ℝ≥0) * (a / 2) = 1 := by
    rw [← mul_div_assoc, show (N.card : ℝ≥0) * a = 2 from mul_div_cancel₀ _ k, div_self two_ne_zero]
  have hz (v) : IsConeOrthogonal F.axis F.inverse (z v) := (F.parallel hχ _).smul_right _
  have split (v) : (D (invFun e v)).point (a • χ) = z v ⊞₂ (a / 2) • F.axis := by
    rw [ProfileDirection.point_smul _ hχ, ← F.uncenter hχ, smul_box, ← mul_smul, mul_one_div]
  change J.interpolate (N.map e) z (e s) = 0 at zero
  unfold profileValue
  rw [J.interpolate_congr (N.map e) _ (fun v => z v ⊞₂ (a / 2) • F.axis) (e s) (fun v _ => split v),
    J.interpolate_shift (N.map e) z (e s) F.opposite (fun v _ => hz v) (fun _ => a / 2),
    Finset.sum_const, nsmul_eq_mul, Finset.card_map, eq, zero, one_smul, zero_box]

omit [Fact p.Prime] in
theorem dist_axis_le (four : J.FourPointProbe) (hk : 0 < N.card) (hχ : ValidProfile p χ)
    (zero : J.ZeroAtThreshold e N s F) (hγ : ValidProfile p γ) (hg : ValidProfile p g)
    (eq : (N.card : ℝ≥0) • γ = (2 : ℝ≥0) • χ + g) :
    dist (J.profileValue e N D s γ) F.axis ≤ coneNorm ((D s).point g) := by
  let k : ℝ≥0 := N.card
  have k0 : 0 < k := Nat.cast_pos.mpr hk
  let a : ℝ≥0 := 2 / k
  have dist_eq (v) :
      dist ((D v).point γ) ((D v).point (a • χ)) = coneNorm ((D s).point g) / (k : ℝ) := by
    rw [eq_div_iff (NNReal.coe_pos.mpr k0).ne', mul_comm, ← MetricCone.dist_smul,
      ← ProfileDirection.point_smul _ hγ, ← ProfileDirection.point_smul _ (hχ.smul a),
      show k • γ = _ from eq, smul_smul, show k * a = 2 from mul_div_cancel₀ _ k0.ne',
      ProfileDirection.point_add _ (hχ.smul _) hg, dist_comm, dist_self_box, ProfileDirection.same_norm _ (D s) hg]
  rw [← J.profile_at_threshold e N s F hk hχ zero]
  refine le_trans (J.sharp_dist four (N.map e) _ _ (e s)) ?_
  change ∑ v ∈ N.map e, dist ((D (invFun e v)).point γ) ((D (invFun e v)).point (a • χ)) ≤ _
  simp only [dist_eq, Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  exact (mul_div_cancel₀ _ (NNReal.coe_pos.mpr k0).ne').le

private theorem identify {x v z : Z} (bound : dist z v ≤ coneNorm x)
    (test : coneInner (v ⊞₂ x) x ≤ coneInner z x) : z = v ⊞₂ x := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  have t := (coneInner_add_le_box x v x).trans ((coneInner_comm _ _).le.trans test)
  rw [coneInner_self, coneInner_comm x v] at t
  have b := pow_le_pow_left₀ dist_nonneg bound 2
  rw [dist_sq_eq] at b
  rw [dist_sq_eq, coneNorm_box_sq]
  linarith only [b, t, coneInner_add_le_box z v x]

omit [Fact p.Prime] in
theorem identify_profile (four : J.FourPointProbe) (hk : 0 < N.card)
    (hst : s ≠ t) (orth : OrthogonalDirections D)
    (hχ : ValidProfile p χ) (zero : J.ZeroAtThreshold e N s F)
    (hγ : ValidProfile p γ) (hg : ValidProfile p g)
    (eq : (N.card : ℝ≥0) • γ = (2 : ℝ≥0) • χ + g)
    (test : coneInner ((D s).point (χ + g)) ((D s).point g) ≤
      coneInner (J.profileValue e N D s γ) ((D s).point g)) :
    J.profileValue e N D s γ = (D s).point (χ + g) ⊞₂ (D t).point χ := by
  have bound := J.dist_axis_le e N s F four hk hχ zero hγ hg eq
  have axes : F.axis ⊞₂ (D s).point g = (D s).point (χ + g) ⊞₂ (D t).point χ := by
    rw [F.decompose hst, ProfileDirection.point_add _ hχ hg]
    have combine := (D s).range_cone.product_box (D t).range_cone
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact orth hst ha hb)
      ⟨χ, hχ, rfl⟩ ⟨g, hg, rfl⟩ ⟨χ, hχ, rfl⟩ (D t).range_cone.zero
    simpa only [box_zero] using combine
  rw [← axes]
  refine identify bound ?_
  have split := (D s).range_cone.product_inner (D t).range_cone
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact orth hst ha hb)
    ⟨χ + g, hχ.add hg, rfl⟩ ⟨g, hg, rfl⟩ ⟨χ, hχ, rfl⟩ (D t).range_cone.zero
  rw [box_zero, coneInner_zero_right, add_zero] at split
  rw [axes, split]
  exact test


-- Project 11 · P.M35418 · lines 46–51
-- Project 11 · P.M06269 · lines 20–27
/-- The full centered formula supplies the critical case. At weight
2/k the scalar gain is zero, so the direction selected at the tie
is irrelevant. This implication uses no estimate on a probe. -/
theorem threshold_of_centered (hk : 2 ≤ N.card) (hχ : ValidProfile p χ)
    (fixed : J.ThreeNodeFixed e F.centered) (center : J.CenteredInterpolation e N s) :
    J.ZeroAtThreshold e N s F := by
  let ω : ℝ≥0 := 2 / N.card
  let R := ProjectiveScore.response N
  have k : (2 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have pos : (0 : ℝ≥0) < N.card := zero_lt_two.trans_le k
  have hi : ω ≤ 1 := (div_le_one pos).2 k
  have eq : (N.card : ℝ) * ω = 2 := by
    exact_mod_cast (show (N.card : ℝ≥0) * ω = 2 from mul_div_cancel₀ _ pos.ne')
  have gain : R.gain ω = 0 := NNReal.coe_injective (by rw [(R.active ω eq.ge hi).1, eq, sub_self, NNReal.coe_zero])
  have zero : J.interpolate (N.map e) (fun _ => 0) (e s) = 0 := by
    apply dist_eq_zero.mp
    change coneNorm _ = 0
    exact le_antisymm ((J.norm_le _ _ _).trans (by simp [coneNorm_zero])) (coneNorm_nonneg _)
  have core := center F.centered (fun _ _ h => F.centered_opposite hχ h) fixed (fun _ => 0)
    (fun _ _ _ => coneInner_zero_left _) ω eq.ge hi
  simpa only [ZeroAtThreshold, show (ProjectiveScore.response N).gain ω = 0 from gain,
    MetricCone.zero_smul', box_zero, zero] using core

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
