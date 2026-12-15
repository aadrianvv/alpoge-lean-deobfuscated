/- Reading edition
Bounds the star norm of projective filtration families, characterizes equality, and proves
its preservation under transport, duality, rescaling by powers of p, and orthogonal sums.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperations
public import P.PrimeCoordinates.W.WeightedSupportFiberDecomposition
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit
public import P.PrimeCoordinates.S.SupportFiberLimitsAndUltraproducts
public import P.Auxiliary.P.ProjectiveFiltrationGradedJets
import P.PrimeCoordinates.S.SupportFiberNormsUnderOppositeShifts
import P.PrimeCoordinates.P.ProjectiveCoordinateMetricIdentities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open Classical in
def projectiveStar (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  supportFiberLimit p (Finset.univ.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) t
def projectiveStarNorm (z : OnePoint (ZMod p) → M.F) : ℝ := norm2 (projectiveStar z OnePoint.infty)
namespace EquivariantFiltrationPair
def star (X : EquivariantFiltrationPair a) (l : ℝ≥0) (t : OnePoint K) : M.F := projectiveStar (fun s => l • X.coordinateSetoid s) t
def S (X : EquivariantFiltrationPair a) : ℝ := norm2 (X.star 1 OnePoint.infty)
def IsExtremal (X : EquivariantFiltrationPair a) : Prop :=
  norm2 (X.star 1 OnePoint.infty) = (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty)
def vectorStarAtInfinity (X : EquivariantFiltrationPair a) : M.F := projectiveStar (fun s => X.F (projectiveVector s)) OnePoint.infty
def doubleLowerThreshold (X : EquivariantFiltrationPair a) : ℝ := norm2 X.vectorStarAtInfinity ^ 2
def importedHeightGapProof (X L : EquivariantFiltrationPair a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.coordinateSetoid OnePoint.infty) ((2 : ℝ≥0) • L.coordinateSetoid OnePoint.infty)
structure IsExtremalWitness (X P : EquivariantFiltrationPair a) : Prop where
  compat : Compatible3 X P
  hPreservesExtremal : P.IsExtremal
  eq : X.S = importedHeightGapProof X P
end EquivariantFiltrationPair

section Branching
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_projective_embedding (s : OnePoint (ZMod p)) : Function.invFun (embed2 (K := K) p) (embed2 p s) = s :=
  Function.leftInverse_invFun (embed2 p).injective s
theorem card_projective_image : (Finset.univ.map (embed2 (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_prime_projective_line]
theorem sum_projective_image {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (embed2 (K := K) p), f (Function.invFun (embed2 p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, invFun_projective_embedding]
private theorem three_le_card_projective_image : 3 ≤ (Finset.univ.map (embed2 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_projective_image]; omega
private theorem card_projective_image_sub_two : ((Finset.univ.map (embed2 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_projective_image]; push_cast; ring
private theorem opposite_family_on_projective_image {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → Filtration2.IsOpposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm2 (z s) = n) : EqualNormOppositeFamily (Finset.univ.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [invFun_projective_embedding, invFun_projective_embedding]
  exact fun e => hab (congrArg _ e)
private theorem EquivariantFiltrationPair.opposite_projective_coordinates (X : EquivariantFiltrationPair a) : EqualNormOppositeFamily (Finset.univ.map (embed2 p))
    (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (norm2 (X.coordinateSetoid OnePoint.infty)) :=
  opposite_family_on_projective_image (fun _ _ h => X.opposite_projective_midpoints h) fun s => X.norm_coordinate_eq s _
end Branching
theorem projectiveStarNorm_eq_norm (z : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z = norm2 (projectiveLimit p (Finset.univ.map (embed2 p)) fun v => z (Function.invFun (embed2 p) v)) := (norm_projective_limit_eq_fiber p _ _ _).symm
theorem projectiveStarNorm_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
    (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => FiniteRankModel.mapFiltration φ h (z s)) = projectiveStarNorm z :=
  (congrArg norm2 (supportFiberLimit_map p _ _ _ φ h)).trans (norm_mapFiltration φ h _)
theorem projectiveStarNorm_gl_invariant (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => z (γ • s)) = projectiveStarNorm z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • embed2 p s = embed2 p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (embed2 p)).image (γ' • ·) = Finset.univ.map (embed2 (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := supportFiberLimit_GL_invariant p (Finset.univ.map (embed2 p)) (fun v => z (γ • Function.invFun (embed2 p) v)) OnePoint.infty γ'
  rw [nodes, supportFiberLimit_congr p _ _ (fun v => z (Function.invFun (embed2 p) v)) _ fun v hWitness => ?_] at h
  · exact (congrArg norm2 h).symm.trans (norm_supportFiberLimit_indep p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hWitness
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, invFun_projective_embedding, invFun_projective_embedding,
      smul_inv_smul]
theorem projectiveStarNorm_smul_p (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => (p : ℝ≥0) • z s) = p * projectiveStarNorm z := by
  have h := supportFiberLimit_prime_smul p (fun v : OnePoint K => z (Function.invFun (embed2 p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (norm_supportFiberLimit_indep p _ _ _ _).trans ((congrArg norm2 h).trans (normOf_smul _ _))
theorem EquivariantFiltrationPair.S_eq_projectiveStarNorm (X : EquivariantFiltrationPair a) : X.S = projectiveStarNorm X.coordinateSetoid := by simp only [S, star, _root_.one_smul, projectiveStarNorm]
theorem EquivariantFiltrationPair.extremal_iff_S_eq (X : EquivariantFiltrationPair a) : X.IsExtremal ↔ X.S = (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem projectiveStarNorm_le_map (hM : M.mass2 = 1) (d : FiniteRankModel.DimensionPreservingMap M N) (z : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z ≤ projectiveStarNorm fun s => d.toFiltration3 (z s) := norm_support_fiber_le_of_map p _ _ _ d _
theorem projectiveStarNorm_le_add_sum_dist (hM : M.mass2 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z ≤ projectiveStarNorm z' + ∑ s, dist (z s) (z' s) := by
  have h := dist_supportFiberLimit_le p (Finset.univ.map (embed2 p)) (fun v : OnePoint K => z (Function.invFun (embed2 p) v))
    (fun v => z' (Function.invFun (embed2 p) v)) OnePoint.infty
  rw [sum_projective_image fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (projectiveStar z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem projectiveStarNorm_sq_le_of_gram (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, norm2 (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → pairing2 (z s) (z s') = t) : projectiveStarNorm z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine fiber_norm_sq_le_of_constant_gram card_projective_image (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v hWitness v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hWitness
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [invFun_projective_embedding, invFun_projective_embedding]
  exact fun e => h (congrArg _ e)
theorem projectiveStarNorm_box_const_sq (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : Filtration2.IsOpposite n n')
    (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (h0 : ∑ s, pairing2 (z s) n = 0) :
    projectiveStarNorm (fun s => z s ⊞₂ n) ^ 2 = projectiveStarNorm z ^ 2 + (p + 1) ^ 2 * norm2 n ^ 2 := by
  have h₁ := fiber_norm_sq_opposite_shifts (p := p) (N := Finset.univ.map (embed2 p))
    (z := fun v : OnePoint K => z (Function.invFun (embed2 p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_projective_image fun s => pairing2 (z s) n, h0] at h₁
  simpa [card_prime_projective_line, projectiveStarNorm, projectiveStar] using h₁
theorem projectiveStarNorm_rescaled_eq_zero (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → Filtration2.IsOpposite (z s) (z t)) {n : ℝ}
    (hn : ∀ s, norm2 (z s) = n) (h : (p - 1) * n ≤ projectiveStarNorm z) : projectiveStarNorm (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [projectiveStarNorm_eq_norm] at h ⊢
  refine (opposite_family_on_projective_image ho hn).norm_limit_eq_zero_at_critical_scale three_le_card_projective_image (by rwa [card_projective_image_sub_two]) ?_
  rw [card_projective_image]
  push_cast
  field_simp
namespace EquivariantFiltrationPair
variable {X Y Z L : EquivariantFiltrationPair a} (hM : M.mass2 = 1)
include hM
theorem star_eq_smul_star_one (X : EquivariantFiltrationPair a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, smul_projective_coordinate, _root_.one_smul]
theorem norm_star_eq_S_smul (X : EquivariantFiltrationPair a) (l : ℝ≥0) (t) : norm2 (X.star l t) = (l • X).S := by
  rw [star_eq_smul_star_one hM]
  exact norm_supportFiberLimit_indep p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [EquivariantFiltrationPair.star, h.coordinateSetoid]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg norm2 (h.star hM 1 _)
theorem transfer_star (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) (l t) : (X.transfer3 i).star l t = i.toFiltration3 (X.star l t) := by
  simp only [star, projectiveStar, transfer_projective_coordinate, EquivariantEmbedding.toFiltration3, ← isoTransfer_smul, supportFiberLimit_map]
theorem transfer_S (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : (X.transfer3 i).S = X.S :=
  (congrArg norm2 (transfer_star hM i X 1 _)).trans (norm_mapFiltration _ _ _)
theorem dual_S (X : EquivariantFiltrationPair a) : X.dualValuation.S = X.S := by
  obtain ⟨γ, h⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, funext (h X), projectiveStarNorm_gl_invariant]
theorem reindex_S (X : EquivariantFiltrationPair a) (ι) : (X.upper_companion ι).S = X.S := by
  obtain ⟨g, h⟩ := exists_action_upper_companion_coords (a := a) ι
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, funext (h X)]
  exact projectiveStarNorm_map _ _ _
theorem S_le_of_affine_compatible {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.AffineCompatible X X') : X.S ≤ X'.S := by
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, funext h.coordinateSetoid]
  exact projectiveStarNorm_le_map hM d.toDimensionPreservingMap _
theorem vectorStarNorm_sq_eq (X : EquivariantFiltrationPair a) : X.doubleLowerThreshold = (p + 1) ^ 2 * norm2 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : Filtration2.IsOpposite ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := smul_box_eq_zero X.opposite_V _
  have h := projectiveStarNorm_box_const_sq hM X.coordinateSetoid ho (fun s => (compatible_iff_params_ok ho).2
    (((compatible_iff_params_ok X.opposite_V).1 (X.compatible_refl.cancels_plane_projective_values s).1).smul_left2 _))
    (Finset.sum_eq_zero fun s _ => X.gram_coordinate_half_V_eq_zero s)
  simp only [(X.midpoint_box_half_plane _).1] at h
  rw [normOf_smul, mul_pow, norm_V_sq, ← S_eq_projectiveStarNorm] at h
  refine h.trans ?_
  push_cast
  ring
theorem S_le_sub_one_mul_norm (X : EquivariantFiltrationPair a) : X.S ≤ (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty) := by
  rw [S_eq_projectiveStarNorm, projectiveStarNorm_eq_norm, ← card_projective_image_sub_two (K := K)]
  exact X.opposite_projective_coordinates.norm_limit_le (Nat.le_of_succ_le three_le_card_projective_image)
theorem S_le_add_mul_dist (X Y : EquivariantFiltrationPair a) : X.S ≤ Y.S + (p + 1) * dist (X.coordinateSetoid OnePoint.infty) (Y.coordinateSetoid OnePoint.infty) := by
  have h := projectiveStarNorm_le_add_sum_dist hM X.coordinateSetoid Y.coordinateSetoid
  rw [Finset.sum_congr rfl fun s _ => dist_coordinate_eq X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_prime_projective_line,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm]
theorem S_smul_p (X : EquivariantFiltrationPair a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, funext (smul_projective_coordinate _ X), projectiveStarNorm_smul_p]
omit [IsAlgClosed K] hM in
theorem scaled_coordinate_dist_sq (h : Compatible3 X L) : importedHeightGapProof X L ^ 2 =
    ((p + 1) ^ 2 * norm2 (X.f 0) ^ 2 - 4 * (p + 1) * pairing4 X L + 4 * norm2 (L.f 0) ^ 2) / 2 := by
  rw [importedHeightGapProof, dist_sq_eq_norm_sq_sub_inner, normOf_smul, normOf_smul, inner_smul_smul, mul_pow, mul_pow, norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half, h.gram_coordinate_same]
  push_cast
  ring
theorem IsExtremal.S_rescaled_eq_zero (h : L.IsExtremal) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [S_eq_projectiveStarNorm, funext (smul_projective_coordinate _ L)]
  exact projectiveStarNorm_rescaled_eq_zero hM L.coordinateSetoid (fun _ _ h => L.opposite_projective_midpoints h) (fun s => L.norm_coordinate_eq s _) (S_eq_projectiveStarNorm L ▸ (extremal_iff_S_eq L).1 h).ge
theorem S_le_scaled_coordinate_dist (X : EquivariantFiltrationPair a) (h : L.IsExtremal) : X.S ≤ importedHeightGapProof X L := by
  have h₁ := S_le_add_mul_dist hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := MetricCone.dist_smul_smul ((p : ℝ≥0) + 1) (X.coordinateSetoid OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.coordinateSetoid OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.S_rescaled_eq_zero hM, zero_add, smul_projective_coordinate, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem IsExtremal.exists_weighted_realization (h : X.IsExtremal) : ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness (Finset.univ.map (embed2 p))
    (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (norm2 (X.coordinateSetoid OnePoint.infty)) w :=
  X.opposite_projective_coordinates.exists_witness_of_norm_ge three_le_card_projective_image (by rw [card_projective_image_sub_two, ← projectiveStarNorm_eq_norm, ← S_eq_projectiveStarNorm]; exact ((extremal_iff_S_eq X).1 h).ge)
theorem extremal_of_le_S (h : (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty) ≤ X.S) : X.IsExtremal := le_antisymm (S_le_sub_one_mul_norm hM X) h
theorem extremal_of_le_S_sq (h : (p - 1) ^ 2 * norm2 (X.coordinateSetoid OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.IsExtremal :=
  extremal_of_le_S hM (le_of_sq_le_sq (by rwa [mul_pow]) (normOf_nonneg _))
open Classical in
theorem IsExtremal.residue_zero_iff_exists_nsmul (h : X.IsExtremal) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    supportFiberLimit p (T.map (embed2 p)) (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (embed2 p s) = X.coordinateSetoid s := by
  obtain ⟨w, hw⟩ := h.exists_weighted_realization
  have sub : T.map (embed2 (K := K) p) ⊆ Finset.univ.map (embed2 p) := Finset.map_subset_map.2 T.subset_univ
  rw [← generic_fiber_projective_limit, (hw.mono sub).limit_eq_smul_witness (X.opposite_projective_coordinates.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.eval2 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.norm_coordinate_eq _ _), invFun_projective_embedding]
theorem IsExtremal.congr (h : X.IsExtremal) (e : Eqv X Y) : Y.IsExtremal := by
  rwa [extremal_iff_S_eq, ← e.S hM, ← e.coordinateSetoid]
theorem extremal_smul_p_iff : ((p : ℝ≥0) • X).IsExtremal ↔ X.IsExtremal := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [extremal_iff_S_eq, extremal_iff_S_eq, S_smul_p hM, smul_projective_coordinate, normOf_smul, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem IsExtremal.smul_zpow_p (h : X.IsExtremal) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsExtremal := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).IsExtremal ↔ (((p : ℝ≥0) ^ n) • X).IsExtremal := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← EquivariantFiltrationPair.smul_smul2, extremal_smul_p_iff hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, EquivariantFiltrationPair.one_smul3]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem extremal_zero_smul (X : EquivariantFiltrationPair a) : ((0 : ℝ≥0) • X).IsExtremal := extremal_of_le_S hM <| by
  rw [smul_projective_coordinate, MetricCone.zero_smul2, normOf_zero, mul_zero]
  exact normOf_nonneg _
theorem IsExtremal.of_tendsto {X : ℕ → EquivariantFiltrationPair a} (h : ∀ n, (X n).IsExtremal)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.IsExtremal := by
  have lim : Tendsto (fun n => dist ((X n).coordinateSetoid OnePoint.infty) (Y.coordinateSetoid OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_coordinate_le_average (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact extremal_of_le_S hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((extremal_iff_S_eq _).1 (h n)).ge.trans (S_le_add_mul_dist hM (X n) Y))
theorem IsExtremal.of_affine_compatible {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : X.IsExtremal) (hd : d.AffineCompatible X X') :
    X'.IsExtremal := by
  have hN : N.mass2 = 1 := (mass_eq_of_dimensionMap d.toDimensionPreservingMap).trans hM
  refine extremal_of_le_S hN (le_trans ?_ (S_le_of_affine_compatible hM hd))
  rw [hd.coordinateSetoid, EquivariantDimensionMap.toFiltration3, norm_toFiltration, (extremal_iff_S_eq X).1 h]
theorem extremal_transfer_iff (i : EquivariantEmbedding a b) : (X.transfer3 i).IsExtremal ↔ X.IsExtremal := by
  rw [extremal_iff_S_eq, extremal_iff_S_eq, transfer_S hM, transfer_projective_coordinate, EquivariantEmbedding.toFiltration3, norm_mapFiltration]
theorem IsExtremal.dualValuation (h : X.IsExtremal) : X.dualValuation.IsExtremal := by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  rwa [extremal_iff_S_eq, dual_S hM, hγ, norm_coordinate_eq X _ OnePoint.infty]
theorem IsExtremal.upper_companion (h : X.IsExtremal) (ι) : (X.upper_companion ι).IsExtremal := by
  obtain ⟨g, hg⟩ := exists_action_upper_companion_coords (a := a) ι
  rwa [extremal_iff_S_eq, reindex_S hM, hg, GroupAction2.toFiltration3, norm_mapFiltration]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem IsCompatibleDecomposition.norm_coordinate_sq_eq_half (h : IsCompatibleDecomposition X Y Z) (h0 : EquivariantFiltrationPair.pairing4 X Y = 0) (s) :
    norm2 (Z.coordinateSetoid s) ^ 2 = norm2 (X.coordinateSetoid s) ^ 2 + norm2 (Y.coordinateSetoid s) ^ 2 := by
  rw [h.coordinateSetoid, normOf_box_sq, h.1.gram_coordinate_eq_zero h0, mul_zero, add_zero]
theorem IsExtremal.sum2 (h : IsCompatibleDecomposition X Y Z) (h0 : pairing4 X Y = 0) (hX : X.IsExtremal) (hY : Y.IsExtremal) :
    Z.IsExtremal := by
  obtain ⟨w, hw⟩ := hX.exists_weighted_realization
  obtain ⟨w', hw'⟩ := hY.exists_weighted_realization
  refine extremal_of_le_S_sq hM ?_
  rw [h.norm_coordinate_sq_eq_half h0, S_eq_projectiveStarNorm, funext h.coordinateSetoid, projectiveStarNorm_eq_norm, ← card_projective_image_sub_two (K := K)]
  exact hw.norm_limit_sq_orthogonal_box_ge hw' X.opposite_projective_coordinates Y.opposite_projective_coordinates three_le_card_projective_image fun _ _ _ _ => h.1.gram_coordinate_eq_zero h0 _ _
theorem IsExtremal.coordinateSubmodule (h : IsCompatibleDecomposition X Y Z) (h0 : pairing4 X Y = 0) (hDataZ : Z.IsExtremal) : X.IsExtremal := by
  have h₁ : projectiveStarNorm (fun s => X.coordinateSetoid s ⊞₂ Y.coordinateSetoid s) ^ 2 ≤ projectiveStarNorm X.coordinateSetoid ^ 2 + _ :=
    fiber_norm_sq_le_add_opposite_family hM Y.opposite_projective_coordinates (Nat.le_of_succ_le three_le_card_projective_image) (fun _ _ _ _ => h.1.gram_coordinate_eq_zero h0 _ _) _
  rw [← funext h.coordinateSetoid, ← S_eq_projectiveStarNorm, ← S_eq_projectiveStarNorm, (extremal_iff_S_eq Z).1 hDataZ, mul_pow, h.norm_coordinate_sq_eq_half h0, card_projective_image_sub_two] at h₁
  exact extremal_of_le_S_sq hM (by linarith)
theorem extremal_of_vectorStarNorm_sq_ge (h : (p ^ 2 + 1) * norm2 (X.f 0) ^ 2 ≤ X.doubleLowerThreshold) : X.IsExtremal := by
  rw [vectorStarNorm_sq_eq hM] at h
  refine extremal_of_le_S_sq hM ?_
  rw [norm_coordinate_sq_eq_half]
  linarith
theorem IsExtremalWitness.of_affine_compatible {d : EquivariantDimensionMap a b} {P : EquivariantFiltrationPair a} {X' P' : EquivariantFiltrationPair b} (h : IsExtremalWitness X P) (hX : d.AffineCompatible X X')
    (hP : d.AffineCompatible P P') : IsExtremalWitness X' P' := by
  have hN : N.mass2 = 1 := (mass_eq_of_dimensionMap d.toDimensionPreservingMap).trans hM
  obtain ⟨hc, hip⟩ := hX.realizations_compatible hP h.compat
  have hu := h.hPreservesExtremal.of_affine_compatible hM hP
  have hg : importedHeightGapProof X' P' = importedHeightGapProof X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change importedHeightGapProof X' P' ^ 2 = importedHeightGapProof X P ^ 2
    rw [scaled_coordinate_dist_sq hc, scaled_coordinate_dist_sq h.compat, hip, hX.1, hP.1, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, norm_toFiltration, norm_toFiltration]
  exact ⟨hc, hu, le_antisymm (S_le_scaled_coordinate_dist hN X' hu) (by rw [hg, ← h.eq]; exact S_le_of_affine_compatible hM hX)⟩
end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
