/- Reading edition
Derives orthogonality and additive distance and Gram formulas for independent filtrations,
constructs flat subcones, and shows that zero first moment implies nonpositive pairing
with invariant filtrations under the disjoint dimension product hypothesis.
-/

module

public import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation
public import P.PrimeCoordinates.A.AsymptoticDistanceAndCancellation
import P.PrimeCoordinates.G.GaussianIndependenceAndCenteredIndicators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem InFixedPolar.mean2 {x : W.M.F} (h : InFixedPolar x) : x.mean2 = 0 := first_moment_eq_zero_of_fixed_polar h
theorem polar_of_adapted_path {x : PartitionPath CoordSlot} (h : x.IsAdapted2) : InFixedPolar (W.F x) := inFixedPolar_of_adapted h
theorem polar_partitionElement {Z : SampleDomain → Γ} (h : Loc Z) : InFixedPolar (partitionValue W Z) := polar_of_adapted_path (partitionPath_isAdapted h)
theorem SignedDigitExpansion.outputNode (B : SignedDigitExpansion) : InFixedPolar (B.top W) ∧ InFixedPolar (B.neg2 W) := by
  refine ⟨polar_of_adapted_path ?_, (polar_of_adapted_path ⟨B.I, PartitionPath.supported_negative_step le_top⟩).g B.g⟩
  rw [SignedDigitExpansion.coord3, ← PartitionPath.move_F]
  exact PartitionPath.IsAdapted2.move ⟨B.I, PartitionPath.supported_F le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem polar_weighted_box {x x' : W.M.F} (h : InFixedPolar x) (h' : InFixedPolar x') (h'' : InFixedPolar (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, GloballyFixed p → pairing2 x p = 0 ∧ pairing2 x' p = 0) (a b : ℝ≥0) : InFixedPolar (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [inner_comm] at this ⊢
  exact (gram_combination_eq_zero ((inner_comm _ _).trans (h0 p hp).1) ((inner_comm _ _).trans (h0 p hp).2) this a b).le

private theorem orthogonal_of_cancelsOnSteps {a a' x : W.M.F} (h : Filtration2.IsOpposite a a') (hx : Filtration2.CancelsOnSteps a a' x) : Orthogonal2 a a' x :=
  (h.compatible_iff_inner_add_eq_zero x).1 hx
private theorem gram_box_smul_of_orthogonal {a a' x p : W.M.F} (h : Filtration2.IsOpposite a a') (hx : Orthogonal2 a a' x) (hp : Orthogonal2 a a' p) (c : ℝ≥0) :
    pairing2 (x ⊞₂ c • a) p = pairing2 x p + c * pairing2 a p := by
  rw [inner_comm, Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero h c) (hx.smul_left2 c) (hp.smul_left2 c), inner_smul_right2, inner_comm p, inner_comm p]
theorem ControlledApprox.outputNode {Ξ targetFiltration x y : W.M.F} (hFiltrationRelation : Filtration2.IsOpposite Ξ targetFiltration) (hy : Filtration2.CancelsOnSteps Ξ targetFiltration y) (h : ControlledApprox Ξ x y) (hN : InFixedPolar y)
    (hk : ∀ p : W.M.F, GloballyFixed p → Filtration2.CancelsOnSteps Ξ targetFiltration p ∧ pairing2 Ξ p = 0) (t : ℝ≥0) : InFixedPolar (x ⊞₂ t • Ξ) := fun p hp => by
  have hYCompatible := orthogonal_of_cancelsOnSteps hFiltrationRelation hy
  have hShiftCancels : Filtration2.CancelsOnSteps Ξ targetFiltration (y ⊞₂ t • Ξ) := (hFiltrationRelation.compatible_iff_inner_add_eq_zero _).2 (Orthogonal2.box hFiltrationRelation hYCompatible ((compatible_self_of_box_eq_zero hFiltrationRelation).smul t))
  have hShiftPairZero : asymptoticDist Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendsto_dist_translates Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendsto_dist_translates Ξ _ _) ?_
    simpa only [box_smul_assoc, Function.comp_def] using lim
  have := gram_le_add_asymptotic_dist_mul_norm (x := x ⊞₂ t • Ξ) hFiltrationRelation hShiftCancels (hk p hp).1
  rw [hShiftPairZero, zero_mul, add_zero, gram_box_smul_of_orthogonal hFiltrationRelation hYCompatible (orthogonal_of_cancelsOnSteps hFiltrationRelation (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem indicator2 {I : Finset CoordSlot} {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsAdapted2 W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : IsDisjointGenerated W I S) :
    FiniteRankModel.size2 (M := W.M) (S ⊓ SubmoduleModel.Sub.pow ι U) = FiniteRankModel.size2 S * FiniteRankModel.size2 U := dim_inf_eq_mul_of_supported hU hS
theorem gram_eq_zero_of_on_adapted {B : SignedDigitExpansion} {x y : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) : pairing2 x y = 0 := by
  rw [← inner_smul_smul2 B.g⁻¹, gram_eq_zero_of_polar_supported (hN.g _) hx hy]
theorem gram_eq_zero_of_disjoint_support {I I' : Finset CoordSlot} (hd : Disjoint I I') {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (hy : SupportedOn I' y) : pairing2 x y = 0 := gram_eq_zero_of_polar_supported hN hx (hy.agreeOff hd)
theorem gram_eq_zero_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) : pairing2 x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.exists_representative_of_blocks
  gram_eq_zero_of_on_adapted hN (hx.on hB) (hy.agreeOff hB')
omit [W.IsDense] in
private theorem GloballyFixed.supportedOn_empty {p : W.M.F} (hp : GloballyFixed p) : SupportedOn ∅ p := fun g _ _ _ => hp g
private theorem GloballyFixed.agreeOff {p : W.M.F} (hp : GloballyFixed p) (B : SignedDigitExpansion) : B.IsAdapted W p := by
  rw [SignedDigitExpansion.IsAdapted, hp]
  exact hp.supportedOn_empty.agreeOff (Finset.disjoint_empty_right _)
theorem InFixedPolar.gram_eq_zero_of_finite_support {x p : W.M.F} (hN : InFixedPolar x) (hx : FinitelySupported x) (hp : GloballyFixed p) : pairing2 x p = 0 :=
  let ⟨I, hI⟩ := hx
  gram_eq_zero_of_disjoint_support (Finset.disjoint_empty_right I) hN hI hp.supportedOn_empty
omit [W.IsDense] in
private theorem isSubcone_ray (x : W.M.F) : IsBoxCone (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, MetricCone.zero_smul2 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩
private theorem ray_adapted_product_formulas {B : SignedDigitExpansion} {x y y' : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hy' : B.IsAdapted W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    pairing2 (a • x ⊞₂ y) (b • x ⊞₂ y') = pairing2 (a • x) (b • x) + pairing2 y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  orthogonal_subcones_box_identities (isSubcone_ray x) B.isCone_and_isClosed_adapted.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [inner_smul_left2, gram_eq_zero_of_on_adapted hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem gram_box_eq_of_adapted {B : SignedDigitExpansion} {x y u : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hu : B.IsAdapted W u) :
    pairing2 (x ⊞₂ y) u = pairing2 y u := by simpa using (ray_adapted_product_formulas hN hx hy hu 1 0).2.1
theorem dist_box_and_assoc_of_adapted {B : SignedDigitExpansion} {x y y' : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hy' : B.IsAdapted W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (ray_adapted_product_formulas hN hx hy hy' 1 1).1),
    by simpa using (ray_adapted_product_formulas hN hx hy hy' 1 0).2.2.symm⟩
theorem dist_box_and_assoc_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.exists_representative_of_blocks
  dist_box_and_assoc_of_adapted hN (hx.on hB) (hy.agreeOff hB') (hy'.agreeOff hB')
theorem polar_box_of_adapted {B : SignedDigitExpansion} {x y : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hN' : InFixedPolar y) :
    InFixedPolar (x ⊞₂ y) := fun p hp => (gram_box_eq_of_adapted hN hx hy (hp.agreeOff B)).trans_le (hN' p hp)
theorem invariantPart_and_polar_box_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) : fixedProj (x ⊞₂ y) = fixedProj y ∧ (InFixedPolar y → InFixedPolar (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  ⟨proj_eq_of_inner_eq_on_subcone globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 fun _ hp => gram_box_eq_of_adapted hN (hx.on hB) (hy.agreeOff hB') (GloballyFixed.agreeOff hp B),
    polar_box_of_adapted hN (hx.on hB) (hy.agreeOff hB')⟩
theorem subcone_adapted_product_formulas {B : SignedDigitExpansion} {𝒦 : Set W.M.F} (hClosed16 : IsBoxCone 𝒦) (hN : ∀ x ∈ 𝒦, InFixedPolar x ∧ B.On2 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.IsAdapted W y) (hy' : B.IsAdapted W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  orthogonal_subcones_box_identities hClosed16 B.isCone_and_isClosed_adapted.1 (fun x hx _ hy => gram_eq_zero_of_on_adapted (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem indep_product_formulas {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : InFixedPolar x) (hN' : InFixedPolar x')
    (hNondeg15 : InFixedPolar (x ⊞₂ x')) (hx : Invariant2 Z x) (hx' : Invariant2 Z x') (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have flat := flat_subcone_two_generators x x'
  refine subcone_adapted_product_formulas (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.agreeOff hB')
    (hy'.agreeOff hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨polar_weighted_box hN hN' hNondeg15 (fun p hp => ⟨hN.gram_eq_zero_of_finite_support (hx.finitely_supported h.1) hp, hN'.gram_eq_zero_of_finite_support (hx'.finitely_supported h.1) hp⟩) a b,
    (on_closed_subcone B).1.box _ ((on_closed_subcone B).1.smul a _ (hx.on hB)) _ ((on_closed_subcone B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem exists_separating_expansions {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z) :
    ∃ B : σ → SignedDigitExpansion, ∀ α, (∀ x : W.M.F, Invariant2 (Z α) x → (B α).On2 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, Invariant2 (Z β) x → ∃ J, Disjoint (B α).I J ∧ SupportedOn J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.exists_injective_variable_code
  have on : ∀ α (x : W.M.F), Invariant2 (Z α) x → SupportedOn (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).supported_on_of_depends_on (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def listBoxSum {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem smul_listBoxSum {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • listBoxSum l u = listBoxSum l fun α => c • u α := by
  induction l with
  | nil => exact MetricCone.smul_zero2 c
  | cons a l ih => exact (smul_box c (u a) (listBoxSum l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem listBoxSum_mem {σ : Type} {𝒦 : Set W.M.F} (h : IsBoxCone 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : listBoxSum l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem listBoxSum_single {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → listBoxSum l u = u a) ∧ (a ∉ l → listBoxSum l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : listBoxSum (b :: l) u = u b ⊞₂ listBoxSum l u := rfl
    rcases eq_or_ne b a with rfl | hNonzero
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, box_zero], by simp⟩
    · simpa [e, hu b hNonzero, hNonzero.symm] using ih hl

private theorem listBoxSum_product_formulas {σ : Type} {B : σ → SignedDigitExpansion} {𝒦 : σ → Set W.M.F} (hClosed16 : ∀ α, IsBoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ (B α).On2 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).IsAdapted W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    InFixedPolar (listBoxSum l x) ∧ dist (listBoxSum l x) (listBoxSum l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      pairing2 (listBoxSum l x) (listBoxSum l x') = (l.map fun α => pairing2 (x α) (x' α)).sum ∧
      listBoxSum l x ⊞₂ listBoxSum l x' = listBoxSum l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (inner_zero_left2 p).le, by simp [listBoxSum], inner_zero_left2 _, box_zero _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have hBoxAux : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).IsAdapted W (listBoxSum l u) := fun u hu =>
      listBoxSum_mem (B a).isCone_and_isClosed_adapted.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := subcone_adapted_product_formulas (hClosed16 a) (hN a) (hx a) (hx' a) (hBoxAux x hx) (hBoxAux x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨polar_box_of_adapted (hN a _ (hx a)).1 (hN a _ (hx a)).2 (hBoxAux x hx) i₁, p₁, p₂, p₃⟩

private theorem indep_sum_product_formulas {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z)
    {𝒦 : σ → Set W.M.F} (hClosed16 : ∀ α, IsBoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    InFixedPolar (coneSum Finset.univ x) ∧ dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      pairing2 (coneSum Finset.univ x) (coneSum Finset.univ x') = ∑ α, pairing2 (x α) (x' α) ∧
      coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := exists_separating_expansions (W := W) h
  simp only [← Finset.sum_map_toList]
  exact listBoxSum_product_formulas hClosed16 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, hIndexJ⟩ := (hB α).2 β hβ y (hN β y hy).2; hIndexJ.agreeOff hd) hx hx'
    (Finset.nodup_toList _)

private theorem isSubcone_indep_sums {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z)
    {𝒦 : σ → Set W.M.F} (hClosed16 : ∀ α, IsBoxCone (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) :
    IsBoxCone {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = coneSum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • coneSum Finset.univ x = coneSum Finset.univ fun α => c • x α :=
    fun c x => smul_listBoxSum _ x c
  refine ⟨⟨fun _ => 0, fun α => (hClosed16 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (hClosed16 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (hClosed16 α).box _ (hx α) _ (hx' α), (indep_sum_product_formulas h hClosed16 hN hx hx').2.2.2⟩

theorem indep_sum_with_extra_factor {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} {Z' : SampleDomain → Δ} (h : mutuallyIndep Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (hClosed16 : ∀ α, IsBoxCone (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InFixedPolar x ∧ Invariant2 (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    InFixedPolar (coneSum Finset.univ x) ∧
    dist (coneSum Finset.univ x ⊞₂ y) (coneSum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    pairing2 (coneSum Finset.univ x ⊞₂ y) (coneSum Finset.univ x' ⊞₂ y') = ∑ α, pairing2 (x α) (x' α) + pairing2 y y' ∧
    coneSum Finset.univ x ⊞₂ coneSum Finset.univ x' = coneSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.exists_representative_of_blocks
  obtain ⟨i₁, i₂, i₃, i₄⟩ := indep_sum_product_formulas h hClosed16 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = coneSum Finset.univ x}, InFixedPolar z ∧ B.On2 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(indep_sum_product_formulas h hClosed16 hN hu hu).1, (on_closed_subcone B).1.coneSum fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := subcone_adapted_product_formulas (isSubcone_indep_sums h hClosed16 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.agreeOff hB') (hy'.agreeOff hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem exists_flatSubcone_of_indep {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z) {x : σ → W.M.F}
    (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, InFixedPolar y ∧ Invariant2 (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (stabilizer_fixed_closed_subcone (Z α)).1.smul c _ (hx α).2⟩
  have hCoord := fun α => isSubcone_ray (x α)
  have cone := isSubcone_indep_sums h hCoord hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(indep_sum_product_formulas h hCoord hN hu hv).2.2.2, (indep_sum_product_formulas h hCoord hN hw fun α => (hCoord α).box _ (hu α) _ (hv α)).2.2.1,
      (indep_sum_product_formulas h hCoord hN hw hu).2.2.1, (indep_sum_product_formulas h hCoord hN hw hv).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := hv α
    rw [← ha, ← hb, smul_box_smul_same, inner_smul_right2, inner_smul_right2, inner_smul_right2, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (hCoord β).zero]
    · exact (((listBoxSum_single (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (indep_sum_product_formulas h hCoord hN hu hu).1
theorem cancellation_and_gram_of_adapted {B : SignedDigitExpansion} {a a' y : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ B.On2 a) (ha' : InFixedPolar a' ∧ B.On2 a')
    (hy : B.IsAdapted W y) : Filtration2.CancelsOnSteps a a' y ∧ pairing2 a y = 0 ∧ pairing2 a' y = 0 := by
  have e := gram_eq_zero_of_on_adapted ha.1 ha.2 hy
  have e' := gram_eq_zero_of_on_adapted ha'.1 ha'.2 hy
  exact ⟨(h.compatible_iff_inner_add_eq_zero y).2 (by rw [inner_comm y, inner_comm y, e, e', add_zero]), e, e'⟩
theorem cancellation_and_gram_of_invariant {a a' p : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ FinitelySupported a) (ha' : InFixedPolar a' ∧ FinitelySupported a')
    (hp : GloballyFixed p) : Filtration2.CancelsOnSteps a a' p ∧ pairing2 a p = 0 ∧ pairing2 a' p = 0 := by
  have e := ha.1.gram_eq_zero_of_finite_support ha.2 hp
  have e' := ha'.1.gram_eq_zero_of_finite_support ha'.2 hp
  exact ⟨(h.compatible_iff_inner_add_eq_zero p).2 (by rw [inner_comm p, inner_comm p, e, e', add_zero]), e, e'⟩
theorem polar_box_smul_opposites {a a' x : W.M.F} (h : Filtration2.IsOpposite a a') (ha : InFixedPolar a ∧ FinitelySupported a) (ha' : InFixedPolar a' ∧ FinitelySupported a')
    (hx : InFixedPolar x) (hk : Filtration2.CancelsOnSteps a a' x) (c : ℝ≥0) : InFixedPolar (x ⊞₂ c • a) ∧ InFixedPolar (x ⊞₂ c • a') := by
  have h' : Filtration2.IsOpposite a' a := (box_comm a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := cancellation_and_gram_of_invariant h ha ha' hp
  · rw [gram_box_smul_of_orthogonal h (orthogonal_of_cancelsOnSteps h hk) (orthogonal_of_cancelsOnSteps h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [gram_box_smul_of_orthogonal h' (orthogonal_of_cancelsOnSteps h hk).symm (orthogonal_of_cancelsOnSteps h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem composeLeft {B : SignedDigitExpansion} {x indexedWittVariables : W.M.F} (hx : InFixedPolar x ∧ B.On2 x) (hxc : InFixedPolar indexedWittVariables ∧ B.On2 indexedWittVariables) (h : x ⊞₂ indexedWittVariables = B.top W) :
    Filtration2.IsOpposite x (indexedWittVariables ⊞₂ B.neg2 W) ∧ InFixedPolar (indexedWittVariables ⊞₂ B.neg2 W) ∧ B.On2 (indexedWittVariables ⊞₂ B.neg2 W) ∧
    ∀ u, B.On2 u → (Filtration2.CancelsOnSteps x (indexedWittVariables ⊞₂ B.neg2 W) u ↔ pairing2 u (B.top W) ≤ pairing2 u x + pairing2 u indexedWittVariables) := by
  have of_equiv2 : B.neg2 W ⊞₂ B.top W = 0 := (box_comm _ _).trans B.of_equiv2
  have par : ∀ u : W.M.F, B.On2 u → Orthogonal2 (B.neg2 W) (B.top W) u := fun u hu =>
    (orthogonal_of_cancelsOnSteps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_on hu)).symm
  have hFiltrationAux : Filtration2.IsOpposite x (indexedWittVariables ⊞₂ B.neg2 W) := by
    rw [Filtration2.IsOpposite, ← Orthogonal2.box_assoc2 of_equiv2 (par x hx.2) (par indexedWittVariables hxc.2), h]
    exact B.of_equiv2
  refine ⟨hFiltrationAux, ?_, (on_closed_subcone B).1.box _ hxc.2 _ B.on_top.2, fun u hu => ?_⟩
  · simpa using (polar_box_smul_opposites B.of_equiv2 ⟨B.outputNode.1, B.on_top.1.finitely_supported⟩ ⟨B.outputNode.2, B.on_top.2.finitely_supported⟩ hxc.1
      (SignedDigitExpansion.cancelsOnSteps_of_on hxc.2) 1).2
  · have h₁ := inner_box_left_of_compatible u x indexedWittVariables
    have h₂ : pairing2 u (B.neg2 W) + pairing2 u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [hFiltrationAux.compatible_iff_inner_add_eq_zero, Orthogonal2.inner_box_left_of_compatible of_equiv2 (par indexedWittVariables hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem polar_of_mean_zero_of_dimensionProduct (h : DisjointDimensionProduct PartitionPath.IsAdapted2 W.F) {x : W.M.F} (hx : x.mean2 = 0) : InFixedPolar x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.approxClosure W.basicSubs Unit := fun S =>
    EquivariantModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.center2.translate2 p.mean2 := by rw [Filtration2.center2, Filtration2.translate2_translate2, neg_add_cancel, Filtration2.translate_zero]
  rw [e, W.truncation_eq_zero_of_invariant h dense p hp, Filtration2.inner_translate_right, hx, inner_zero_right2, mul_zero, add_zero]

end AuxiliaryTheory.PrimeCoordinates
