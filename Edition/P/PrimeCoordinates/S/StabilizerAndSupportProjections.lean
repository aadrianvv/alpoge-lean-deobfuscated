/- Reading edition
Combines projection identities and finite stabilizer actions to compute the support
projection of a box sum with disjoint supports and a fixed-polar summand.
-/

module

public import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X}

theorem norm_proj_le (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, pairing2 z u ≤ pairing2 z' u) :
    norm2 (proj 𝒦 z) ≤ norm2 (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := subcone_projection_estimates h hc z
  have h₁ := (subcone_projection_estimates h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [normOf_nonneg (proj 𝒦 z')]

theorem proj_eq_of_gram_bounds (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, pairing2 z v ≤ pairing2 u v)
    (e' : norm2 u ^ 2 ≤ pairing2 z u) : proj 𝒦 z = u := by
  have short := norm_proj_le h hc e
  rw [proj_eq_self (h.closed_convex_nonempty hc) hu] at short
  have hPointBound := (subcone_projection_estimates h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (normOf_nonneg _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem norm_sq_eq_proj_sq_add_dist_sq (h : IsBoxCone 𝒦) (hc : IsClosed 𝒦) (z : X) :
    norm2 z ^ 2 = norm2 (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, (subcone_projection_estimates h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction RenamingGroup X] [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X] {Δ : Type}

def finiteStabilizer (Z : SampleDomain → Δ) (J : Finset CoordSlot) : Subgroup RenamingGroup :=
  diagonal_equalizer_stable (Setoid.ker Z) ⊓ (renamingSubgroup J).subgroupOf (finiteRenamingGroup CoordSlot)

theorem mem_finiteStabilizer_iff {Z : SampleDomain → Δ} {J : Finset CoordSlot} {g : RenamingGroup} : g ∈ finiteStabilizer Z J ↔ rename2 g Z = Z ∧ Renaming g.1 J :=
  and_congr rename_eq_self_iff.symm Iff.rfl

theorem finite_finiteStabilizer (Z : SampleDomain → Δ) (J : Finset CoordSlot) : Finite (finiteStabilizer Z J) :=
  haveI := finite_renamingSubgroup J
  Finite.of_injective (fun g : finiteStabilizer Z J => (⟨g.1.1, g.2.2⟩ : renamingSubgroup J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : renamingSubgroup J => s.1) e))

theorem stabilizerProj_mem_of_orbit_subset {I I₀ : Finset CoordSlot} (hd : Disjoint I I₀) {Z : SampleDomain → Δ} (hDataZ : DependsOn Z (I : Set CoordSlot))
    {y : X} (hy : SupportedOn I y) {A : Set X} (hA : ClosedConvexSet A)
    (h : ∀ (g : RenamingGroup) (J : Finset CoordSlot), rename2 g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    stabilizerProj Z y ∈ A := by
  let F : Finset CoordSlot → Set X := fun J => {v | ∀ g ∈ finiteStabilizer Z (J \ I₀), g • v = v}
  have cc : ∀ J, ClosedConvexSet (F J) := fun J => (fixed_set_closed_subcone _).1.closed_convex_nonempty (fixed_set_closed_subcone _).2
  have anti : Antitone F := fun J J' hIndexJ v hWitness g hg =>
    hWitness g (mem_finiteStabilizer_iff.2 ((mem_finiteStabilizer_iff.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff hIndexJ le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : RenamingGroup) (J : Finset CoordSlot), rename2 g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun hWitness g J hg r hIndexJ => Set.mem_iInter.1 hWitness J g (mem_finiteStabilizer_iff.2 ⟨hg, ?_⟩),
      fun hWitness => Set.mem_iInter.2 fun J g hg =>
        hWitness g _ (mem_finiteStabilizer_iff.1 hg).1 (mem_finiteStabilizer_iff.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint hIndexJ]
  have lim := tendsto_proj_iInter cc anti ⟨0, Set.mem_iInter.2 fun J g _ => action_zero g⟩ y
  rw [inter, restricted_stabilizer_proj_eq hd hDataZ hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := finite_finiteStabilizer Z (J \ I₀)
  let _ := Fintype.ofFinite (finiteStabilizer Z (J \ I₀))
  have : IsIsometricSMul (finiteStabilizer Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (finiteStabilizer Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun hWitness g => hWitness g.1 g.2, fun hWitness g hg => hWitness ⟨g, hg⟩⟩
  rw [fixed, ← orbit_barycenter_eq_proj_fixedPoints]
  refine barycenter_mem _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (mem_finiteStabilizer_iff.1 g.2).1 (mem_finiteStabilizer_iff.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {I I' : Finset CoordSlot}

theorem dist_box_left_of_disjoint_steps {x y y' : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : StepsDisjointGenerated W I y)
    (hy' : StepsDisjointGenerated W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (SignedDigitExpansion.copySupport I).g⁻¹ • v = v := fun v => by rw [SignedDigitExpansion.copySupport, inv_one, one_smul]
  exact (dist_box_and_assoc_of_adapted (B := SignedDigitExpansion.copySupport I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem closed_convex_box_gram_superlevel {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : StepsDisjointGenerated W I y) (u : W.M.F) :
    ClosedConvexSet {w | StepsDisjointGenerated W I w ∧ pairing2 (x ⊞₂ y) u ≤ pairing2 (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := steps_disjoint_generated_closed_cone (W := W) I
  have cont : Continuous fun w : W.M.F => pairing2 (x ⊞₂ w) u :=
    continuous_inner2.comp ((continuous_box.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.closed_convex_nonempty closed).convex w hw.1 w' hw'.1 t ht
  have hTranslateInterp : x ⊞₂ interp w w' t = interp (x ⊞₂ w) (x ⊞₂ w') t := by
    refine eq_geodesic_of_dist_le ht ?_ ?_
    · rw [dist_box_left_of_disjoint_steps hN hx hw.1 mem, dist_box_left_of_disjoint_steps hN hx hw.1 hw'.1, dist_left_geodesic w w' ht]
    · rw [dist_box_left_of_disjoint_steps hN hx mem hw'.1, dist_box_left_of_disjoint_steps hN hx hw.1 hw'.1, dist_geodesic_right w w' ht]
  have hInterpEstimate := geodesic_concave_inner u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [hTranslateInterp, inner_comm _ u, inner_comm _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [inner_comm _ u, inner_comm _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem gram_box_le_stabilizerProj (hd : Disjoint I I') {Z' : SampleDomain → Δ} (hZ' : DependsOn Z' (I' : Set CoordSlot)) {x y u : W.M.F}
    (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : SupportedOn I' y)
    (hu : ∀ (g : RenamingGroup) (J : Finset CoordSlot), rename2 g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    pairing2 (x ⊞₂ y) u ≤ pairing2 (x ⊞₂ stabilizerProj Z' y) u := by
  refine (stabilizerProj_mem_of_orbit_subset hd.symm hZ' hy (closed_convex_box_gram_superlevel hN hx (hy.agreeOff hd) u) fun g J hg r hIndexJ => ?_).2
  refine ⟨(hy.agreeOff hd).g r hIndexJ.symm, le_of_eq ?_⟩
  rw [← inner_smul_smul2 g, smul_box2, hx g J r hIndexJ.symm, hu g J hg r hIndexJ]

theorem supportProj_box_eq_box_fixedProj (hd : Disjoint I I') {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : SupportedOn I' y) :
    supportProj I (x ⊞₂ y) = x ⊞₂ fixedProj y := by
  obtain ⟨cone, closed⟩ := supported_on_closed_subcone (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := subcone_projection_estimates globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 y
  have hGramZero : pairing2 x (fixedProj y) = 0 := hN.gram_eq_zero_of_finite_support ⟨I, hx⟩ inv
  refine proj_eq_of_gram_bounds cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v hWitness => ?_) ?_
  · rw [← stabilizer_proj_const ()]
    exact gram_box_le_stabilizerProj hd (fun _ _ _ => rfl) hN hx hy fun g J _ r hIndexJ => hWitness g J r hIndexJ.symm
  · have h₁ := inner_box_left_of_compatible (x ⊞₂ y) x (fixedProj y)
    have h₂ := inner_box_left_of_compatible x x y
    have h₃ := inner_box_left_of_compatible (fixedProj y) x y
    rw [inner_self, gram_eq_zero_of_disjoint_support hd hN hx hy, inner_comm] at h₂
    rw [inner_comm _ x, hGramZero, inner_comm _ y, inner_comm (fixedProj y)] at h₃
    rw [normOf_box_sq, hGramZero]
    change pairing2 y (fixedProj y) = norm2 (fixedProj y) ^ 2 at sq
    linarith

end AuxiliaryTheory.PrimeCoordinates.EquivariantIndependence
