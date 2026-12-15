import RationalAbc.LocalEstimate.DualityWeights

/-!
# Counting the dimension after reversing the levels

Project 11, P.M19582. Reading of Alpöge–Anonymous–Claude.
The three counting lemmas at lines 15–32 are in WeightedSimplexCount.
Reflect level j in a slot of depth d to d − 1 − j. Under this involution
the dual weight 1/p^(d−1−j) agrees with the ordinary p^(j+1)/p^d.
Thus counting monomials gives the dimension of the truncated dual.

An annihilator counts indices outside the constrained support but still
below the truncation. Translation leaves this dimension unchanged since
both translation by y and translation by −y preserve the truncation.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial


variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def reverseLevel (v : Coordinate dep) : Coordinate dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem reverseLevel_involutive (v : Coordinate dep) : reverseLevel (reverseLevel v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_mapDomain {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem dualWeight_reverseLevel (ω : ι → ℝ) (a : WittMultiIndex dep) : dualIndexWeight p ω (a.mapDomain reverseLevel) = indexWeight p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_mapDomain _ reverseLevel a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have hDepth : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [hDepth, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_reversed_weights (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : WittMultiIndex dep | P (indexWeight p ω a) (indexWeight p ω' a)}.ncard = {a : WittMultiIndex dep | P (dualIndexWeight p ω a) (dualIndexWeight p ω' a)}.ncard := by
  have hinv : ∀ a : WittMultiIndex dep, (a.mapDomain reverseLevel).mapDomain reverseLevel = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (reverseLevel ∘ reverseLevel : Coordinate dep → Coordinate dep) = id from funext reverseLevel_involutive, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain reverseLevel) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, dualWeight_reverseLevel] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain reverseLevel, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← dualWeight_reverseLevel, hinv] using hb

private theorem finrank_support {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem inf_restrictSupport {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem finite_strict_indices (N : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite :=
  (finite_bounded_indices (p := p) N).subset fun a (ha : indexWeight p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_inf_add_annihilator (N : ℝ) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) + Module.finrank K (truncatedAnnihilator p dep K N M) = Module.finrank K (truncatedSpace p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_annihilator_complement {N : ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : Set (WittMultiIndex dep)}
    (h : Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) = Module.finrank K ↥(truncatedSpace p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (truncatedAnnihilator p dep K N M) = ({a : WittMultiIndex dep | indexWeight p 1 a < N} \ s).ncard := by
  have h₁ := finrank_inf_add_annihilator (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_strict_indices (p := p) (dep := dep) N)
  have h₃ : truncatedSpace p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : WittMultiIndex dep | indexWeight p 1 a < N} ∩ s) :=
    inf_restrictSupport _ _
  have h₄ : Module.finrank K (truncatedSpace p dep K N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard := finrank_support _
  rw [h, h₃, h₄, finrank_support] at h₁
  omega

private theorem finrank_inf_comap {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq
set_option maxHeartbeats 800000 in
private theorem finrank_inf_translate (N : ℝ) (y : CoordinateFamily p ι K) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M.comap (translateWitt dep K y).toLinearMap) = Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : CoordinateFamily p ι K), z + z' = 0 → ∀ Q, translateWitt dep K z (translateWitt dep K z' Q) = Q := fun z z' h Q => by
    rw [← translate_add, h, translate_zero, AlgHom.id_apply]
  refine finrank_inf_comap (f := (translateWitt dep K y).toLinearMap)
    (g := (translateWitt dep K (-y)).toLinearMap) (U := truncatedSpace p dep K N) ?_ ?_ ?_ ?_ M
  · intro Q
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
    exact hinv _ _ (add_neg_cancel y) Q
  · intro Q
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
    exact hinv _ _ (neg_add_cancel y) Q
  · intro Q hQ
    rw [AlgHom.toLinearMap_apply]
    exact translate_mem_weightBelow (p := p) (dep := dep) (γ := N) (ω := 1) (fun _ => zero_le_one) y hQ
  · intro Q hQ
    rw [AlgHom.toLinearMap_apply]
    exact translate_mem_weightBelow (p := p) (dep := dep) (γ := N) (ω := 1) (fun _ => zero_le_one) (-y) hQ

theorem finrank_weightBelow (N : ℝ) :
    Module.finrank K (weightBelow p dep K 1 N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard :=
  finrank_support _

theorem finrank_truncatedDual (N : ℝ) :
    Module.finrank K (TruncatedDual p dep K N) = {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_weightBelow]
  exact ncard_reversed_weights 1 1 fun x _ => x < N

theorem finrank_annihilator_translated (N : ℝ) (y : CoordinateFamily p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (translatedWeightAbove dep K y ω θ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ dualIndexWeight p ω a ≤ θ}.ncard := by
  refine (finrank_annihilator_complement (s := {a | θ < indexWeight p ω a}) (finrank_inf_translate N y _)).trans ?_
  rw [← ncard_reversed_weights 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_annihilator_below (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ γ ≤ dualIndexWeight p τ a}.ncard := by
  refine (finrank_annihilator_complement (s := {a | indexWeight p τ a < γ}) rfl).trans ?_
  rw [← ncard_reversed_weights 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem finrank_scaled_lower_bound {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (Coordinate dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (Coordinate dep) * Module.finrank K (TruncatedDual p dep K N) ≤
      Module.finrank K (weightBelow p dep K 1 (θ * N)) := by
  let w : Coordinate dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (coordWeight_pos v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (coordWeight_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (Coordinate dep) / ((Fintype.card (Coordinate dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard ≤ {a : WittMultiIndex dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : indexWeight p 1 a < N) => ha.le) (RationalAbcReading.Elimination.finite_weight_sublevel hw N)
    refine (Nat.cast_le.mpr h₁).trans ((RationalAbcReading.Elimination.weighted_simplex_upper_bound hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_weightBelow, finrank_weightBelow]
  refine le_trans ?_ (RationalAbcReading.Elimination.weighted_simplex_lower_bound hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
