/- Reading edition
Defines a projective star norm by interpolation at infinity over the projective line of
𝔽ₚ, proves the bound S ≤ (p−1)‖·‖ and its invariances, and shows extremal pairs persist
under scaling, sums, transport and limits.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationPairOperationsPart2
public import P.PrimeCoordinates.P.ProjectiveTripleSupportFibreSplitting
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.PrimeCoordinates.S.SupportFibreLimitsAndUltraproducts
public import P.Auxiliary.G.GradedJetMapOnProjectiveFiltrations
import P.PrimeCoordinates.O.OppositePairNormExpansions
import P.PrimeCoordinates.E.EquivariantFiltrationPairCoordinates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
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
  hPreservesExtremal2 : P.IsExtremal
  eq : X.S = importedHeightGapProof X P
end EquivariantFiltrationPair

section Branching
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem invFun_projective_embedding (s : OnePoint (ZMod p)) : Function.invFun (embed2 (K := K) p) (embed2 p s) = s :=
    Function.leftInverse_invFun (embed2 p).injective s

theorem card_projective_image : (Finset.univ.map (embed2 (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, card_prime_projective_line]

theorem sum_projective_image {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (embed2 (K := K) p), f (Function.invFun (embed2 p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [invFun_projective_embedding]

private theorem three_le_card_projective_image : 3 ≤ (Finset.univ.map (embed2 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [card_projective_image]; omega

private theorem card_projective_image_sub_two : ((Finset.univ.map (embed2 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [card_projective_image]; push_cast; ring

private theorem opposite_family_on_projective_image {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → Filtration2.IsOpposite (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, norm2 (z s) = n) : EqualNormOppositeFamily (Finset.univ.map (embed2 p)) (fun v => z (Function.invFun (embed2
        p) v)) n := ⟨by simpa [invFun_projective_embedding] using ho, by simpa [invFun_projective_embedding] using hn⟩

private theorem EquivariantFiltrationPair.opposite_projective_coordinates (X : EquivariantFiltrationPair a) : EqualNormOppositeFamily (Finset.univ.map (embed2 p))
    (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (norm2 (X.coordinateSetoid OnePoint.infty)) := opposite_family_on_projective_image (fun _
        _ h => X.opposite_projective_midpoints h) fun s => X.norm_coordinate_eq s OnePoint.infty

end Branching
theorem projectiveStarNorm_eq_norm (z : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z = norm2 (projectiveLimit p (Finset.univ.map (embed2 p)) fun v => z (Function.invFun (embed2 p) v)) := (norm_projective_limit_eq_fiber
        p _ _ OnePoint.infty).symm

theorem projectiveStarNorm_map (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (h : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) =
    FiniteRankModel.size2 A)
    (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => FiniteRankModel.mapFiltration φ h (z s)) = projectiveStarNorm z := by
  simp only [projectiveStarNorm, projectiveStar]
  rw [supportFiberLimit_map]
  set x := supportFiberLimit p (Finset.univ.map (embed2 (K := K) p)) (fun v => z (Function.invFun (embed2 p) v))
      OnePoint.infty
  exact (Filtration2.inner_le_map_and_norm_map _ _ _ x x).2

theorem projectiveStarNorm_gl_invariant (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => z (γ • s)) =
    projectiveStarNorm z := by
  classical
  set gammaInvMap := (γ⁻¹).map (algebraMap (ZMod p) K) with hGammaMem2
  have hr : ∀ s, embed2 (K := K) p (γ⁻¹ • s) = gammaInvMap • embed2 p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (embed2 (K := K) p)).image (gammaInvMap • ·) = Finset.univ.map (embed2 p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((gammaInvMap • ·) ∘ embed2 (K := K) p) = embed2 p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [projectiveStarNorm, projectiveStar]
  symm
  rw [← supportFiberLimit_GL_invariant p _ (fun v => z (Function.invFun (embed2 p) v)) OnePoint.infty gammaInvMap,
    norm_supportFiberLimit_indep p _ _ (gammaInvMap • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg norm2 (supportFiberLimit_congr p _ _ _ _ fun v hv => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
  have e : gammaInvMap⁻¹ • embed2 (K := K) p s = embed2 p (γ • s) := by
    rw [hGammaMem2, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, invFun_projective_embedding]

theorem projectiveStarNorm_smul_p (z : OnePoint (ZMod p) → M.F) : projectiveStarNorm (fun s => (p : ℝ≥0) • z s) = p * projectiveStarNorm z := by
  have h := supportFiberLimit_prime_smul (p := p) (z := fun v => z (Function.invFun (embed2 p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [projectiveStarNorm, projectiveStar]
  rw [norm_supportFiberLimit_indep p _ _ OnePoint.infty (exists_root_of_pow_eq p 1 OnePoint.infty), h, normOf_smul, NNReal.coe_natCast]

theorem EquivariantFiltrationPair.S_eq_projectiveStarNorm (X : EquivariantFiltrationPair a) : X.S = projectiveStarNorm X.coordinateSetoid := by simp only [S, star, projectiveStarNorm, _root_.one_smul]

theorem EquivariantFiltrationPair.extremal_iff_S_eq (X : EquivariantFiltrationPair a) : X.IsExtremal ↔ X.S = (p - 1) * norm2 (X.coordinateSetoid
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem projectiveStarNorm_le_map (hM : M.mass2 = 1) (d : FiniteRankModel.DimensionPreservingMap M N) (z : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z ≤ projectiveStarNorm fun s => d.toFiltration3 (z s) := norm_support_fiber_le_of_map p _ _ _ d _

theorem projectiveStarNorm_le_add_sum_dist (hM : M.mass2 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    projectiveStarNorm z ≤ projectiveStarNorm z' + ∑ s, dist (z s) (z' s) := by
  set A := supportFiberLimit p (Finset.univ.map (embed2 (K := K) p)) (fun v => z (Function.invFun (embed2 p) v))
      OnePoint.infty
  set B := supportFiberLimit p (Finset.univ.map (embed2 (K := K) p)) (fun v => z' (Function.invFun (embed2 p) v))
      OnePoint.infty
  have t : norm2 A ≤ norm2 B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := dist_supportFiberLimit_le p (Finset.univ.map (embed2 (K := K) p)) (fun v => z (Function.invFun (embed2 p) v))
    (fun v => z' (Function.invFun (embed2 p) v)) OnePoint.infty
  rw [sum_projective_image (fun s => dist (z s) (z' s))] at l
  simp only [projectiveStarNorm, projectiveStar]
  linarith

theorem projectiveStarNorm_sq_le_of_gram (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, norm2
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → pairing2 (z s) (z s') = t) : projectiveStarNorm z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        fiber_norm_sq_le_of_constant_gram (z := fun v => z (Function.invFun (embed2 p) v)) card_projective_image
    (Fact.out : p.Prime).pos (by simpa [invFun_projective_embedding] using hn) (by simpa [invFun_projective_embedding] using ht) _

theorem projectiveStarNorm_box_const_sq (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : Filtration2.IsOpposite
    n n')
    (hk : ∀ s, Filtration2.CancelsOnSteps n n' (z s)) (h0 : ∑ s, pairing2 (z s) n = 0) :
    projectiveStarNorm (fun s => z s ⊞₂ n) ^ 2 = projectiveStarNorm z ^ 2 + (p + 1) ^ 2 * norm2 n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (embed2 (K := K) p), Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 p)
      v)) :=
    fun v _ => hk _
  have e := support_fiber_add_smul p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, card_projective_image] at e
  have i0 := gram_fiber_limit_eq_sum h hk' OnePoint.infty
  rw [sum_projective_image (fun s => pairing2 (z s) n), h0] at i0
  simp only [projectiveStarNorm, projectiveStar]
  rw [e, normOf_box_sq, inner_smul_right2, i0, normOf_smul]
  push_cast
  ring

theorem projectiveStarNorm_rescaled_eq_zero (hM : M.mass2 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → Filtration2.IsOpposite (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, norm2 (z s) = n) (h : (p - 1) * n ≤ projectiveStarNorm z) : projectiveStarNorm (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [projectiveStarNorm_eq_norm]
  refine (opposite_family_on_projective_image ho hn).norm_limit_eq_zero_at_critical_scale three_le_card_projective_image (by rw [card_projective_image_sub_two, ← projectiveStarNorm_eq_norm]; exact h)
      ?_
  rw [card_projective_image]; push_cast; field_simp

namespace EquivariantFiltrationPair
variable {X Y Z L : EquivariantFiltrationPair a} (hM : M.mass2 = 1)
include hM
theorem star_eq_smul_star_one (X : EquivariantFiltrationPair a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, smul_projective_coordinate, _root_.one_smul]

theorem norm_star_eq_S_smul (X : EquivariantFiltrationPair a) (l : ℝ≥0) (t) : norm2 (X.star l t) = (l • X).S := by
  rw [star_eq_smul_star_one hM, S, star, star, projectiveStar, projectiveStar, norm_supportFiberLimit_indep p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [EquivariantFiltrationPair.star, h.coordinateSetoid]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [EquivariantFiltrationPair.S, EquivariantFiltrationPair.S, Eqv.star hM h]

theorem transfer_star (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) (l t) : (X.transfer3 i).star l t = i.toFiltration3 (X.star l t)
    := by
  simp only [star, projectiveStar, transfer_projective_coordinate, EquivariantEmbedding.toFiltration3, ← isoTransfer_smul]
  rw [supportFiberLimit_map]

theorem transfer_S (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a) : (X.transfer3 i).S = X.S := by
  rw [S, S, transfer_star hM]
  exact norm_mapFiltration i.hom (i.size2 Unit) _

theorem dual_S (X : EquivariantFiltrationPair a) : X.dualValuation.S = X.S := by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, show X.dualValuation.coordinateSetoid = fun s => X.coordinateSetoid (γ • s) from funext (hγ X), projectiveStarNorm_gl_invariant]

theorem reindex_S (X : EquivariantFiltrationPair a) (ι) : (X.upper_companion ι).S = X.S := by
  obtain ⟨g, hg⟩ := exists_action_upper_companion_coords (a := a) ι
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, show (X.upper_companion ι).coordinateSetoid = fun s => a.toFiltration3 g (X.coordinateSetoid s) from funext (hg X)]
  exact projectiveStarNorm_map _ _ _

theorem S_le_of_affine_compatible {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.AffineCompatible X X') : X.S ≤ X'.S := by
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, show X'.coordinateSetoid = fun s => d.toFiltration3 (X.coordinateSetoid s) from funext h.coordinateSetoid]
  exact projectiveStarNorm_le_map hM d.toDimensionPreservingMap X.coordinateSetoid

theorem vectorStarNorm_sq_eq (X : EquivariantFiltrationPair a) : X.doubleLowerThreshold = (p + 1) ^ 2 * norm2 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.vectorStarAtInfinity = projectiveStar (fun s => X.coordinateSetoid s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [vectorStarAtInfinity]; congr 1; funext s; exact (X.midpoint_box_half_plane s).1.symm
  have key := projectiveStarNorm_box_const_sq hM X.coordinateSetoid (X.opposite_V.smul (1 / 2))
    (fun s => X.opposite_V.compatible_smul_pair ((compatible_refl X).cancels_plane_projective_values s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.gram_coordinate_vertical_eq_zero s)
  rw [doubleLowerThreshold, e]
  change projectiveStarNorm _ ^ 2 = _
  rw [key, ← S_eq_projectiveStarNorm, normOf_smul, mul_pow, norm_V_sq]
  push_cast
  ring

theorem scale_le_pow (X : EquivariantFiltrationPair a) : X.S ≤ (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty) := by
  rw [S_eq_projectiveStarNorm, projectiveStarNorm_eq_norm, ← card_projective_image_sub_two (K := K)]
  exact X.opposite_projective_coordinates.norm_from_zero_projective_limit_le (by have := three_le_card_projective_image (K := K) (p := p); omega)

theorem S_le_add_mul_dist (X Y : EquivariantFiltrationPair a) : X.S ≤ Y.S + (p + 1) * dist (X.coordinateSetoid OnePoint.infty) (Y.coordinateSetoid
    OnePoint.infty) := by
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm]
  refine (projectiveStarNorm_le_add_sum_dist hM X.coordinateSetoid Y.coordinateSetoid).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => dist_coordinate_eq X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    card_prime_projective_line, nsmul_eq_mul]
  push_cast
  ring

theorem S_smul_p (X : EquivariantFiltrationPair a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [S_eq_projectiveStarNorm, S_eq_projectiveStarNorm, ← projectiveStarNorm_smul_p, show ((p : ℝ≥0) • X).coordinateSetoid = fun s => (p : ℝ≥0) • X.coordinateSetoid s from funext
      (smul_projective_coordinate _ X)]

omit [IsAlgClosed K] hM in
theorem scaled_coordinate_dist_sq (h : Compatible3 X L) : importedHeightGapProof X L ^ 2 =
    ((p + 1) ^ 2 * norm2 (X.f 0) ^ 2 - 4 * (p + 1) * pairing4 X L + 4 * norm2 (L.f 0) ^ 2) / 2 := by
  rw [importedHeightGapProof, dist_sq_eq_norm_sq_sub_inner, normOf_smul, normOf_smul, inner_smul_smul, mul_pow, mul_pow, coordinate_norm_sq_of_orthogonal, coordinate_norm_sq_of_orthogonal,
    h.gram_coordinate_same]
  push_cast
  ring

theorem IsExtremal.S_rescaled_eq_zero (h : L.IsExtremal) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [S_eq_projectiveStarNorm, show ((2 / ((p : ℝ≥0) + 1)) • L).coordinateSetoid = fun s => (2 / ((p : ℝ≥0) + 1)) • L.coordinateSetoid s from
    funext (smul_projective_coordinate _ L)]
  exact projectiveStarNorm_rescaled_eq_zero hM L.coordinateSetoid (fun _ _ hst => L.opposite_projective_midpoints hst) (fun s => L.norm_coordinate_eq s OnePoint.infty)
    (by rw [← S_eq_projectiveStarNorm]; exact h.ge)

theorem S_le_scaled_coordinate_dist (X : EquivariantFiltrationPair a) (h : L.IsExtremal) : X.S ≤ importedHeightGapProof X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (S_le_add_mul_dist hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.S_rescaled_eq_zero hM, zero_add, importedHeightGapProof, smul_projective_coordinate]
  conv_rhs => rw [← hc, ← _root_.smul_smul, MetricCone.dist_smul_smul]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem IsExtremal.exists_weighted_realization (h : X.IsExtremal) : ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness (Finset.univ.map
    (embed2 p))
    (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (norm2 (X.coordinateSetoid OnePoint.infty)) w :=
        X.opposite_projective_coordinates.exists_witness_of_norm_ge three_le_card_projective_image
    (by rw [card_projective_image_sub_two, ← projectiveStarNorm_eq_norm, ← S_eq_projectiveStarNorm]; exact h.ge)

theorem extremal_of_le_S (h : (p - 1) * norm2 (X.coordinateSetoid OnePoint.infty) ≤ X.S) : X.IsExtremal :=
    le_antisymm (scale_le_pow hM X) h

theorem extremal_of_le_S_sq (h : (p - 1) ^ 2 * norm2 (X.coordinateSetoid OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.IsExtremal := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine extremal_of_le_S hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from normOf_nonneg _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (normOf_nonneg _)

open Classical in
theorem IsExtremal.residue_zero_iff_exists_nsmul (h : X.IsExtremal) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    supportFiberLimit p (T.map (embed2 p)) (fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) (embed2 p s) = X.coordinateSetoid s := by
  obtain ⟨w, hw⟩ := h.exists_weighted_realization
  have hT' : T.map (embed2 p) ⊆ Finset.univ.map (embed2 (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (embed2 (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← generic_fiber_projective_limit, (hw.mono hT').limit_eq_smul_witness (X.opposite_projective_coordinates.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.eval2 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.norm_coordinate_eq _ _),
      invFun_projective_embedding]

theorem IsExtremal.congr (h : X.IsExtremal) (e : Eqv X Y) : Y.IsExtremal := by
  unfold IsExtremal at *
  rwa [← Eqv.star hM e, ← e.coordinateSetoid]

theorem extremal_smul_p_iff : ((p : ℝ≥0) • X).IsExtremal ↔ X.IsExtremal := by
  rw [extremal_iff_S_eq, extremal_iff_S_eq, S_smul_p hM, smul_projective_coordinate, normOf_smul, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * norm2 (X.coordinateSetoid OnePoint.infty)) = p * ((p - 1) * norm2 (X.coordinateSetoid
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem IsExtremal.smul_zpow_p (h : X.IsExtremal) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).IsExtremal := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, EquivariantFiltrationPair.one_smul3]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← EquivariantFiltrationPair.smul_smul2]
    exact (extremal_smul_p_iff hM).2 ih
  | pred k ih =>
    refine (extremal_smul_p_iff hM).1 ?_
    rw [EquivariantFiltrationPair.smul_smul2, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem extremal_zero_smul (X : EquivariantFiltrationPair a) : ((0 : ℝ≥0) • X).IsExtremal := by
  rw [extremal_iff_S_eq, S_eq_projectiveStarNorm, show ((0 : ℝ≥0) • X).coordinateSetoid = fun _ => 0 from
    funext fun s => by rw [smul_projective_coordinate, MetricCone.zero_smul2]]
  simp only [projectiveStarNorm, projectiveStar, supportFiberLimit_zero, normOf_zero, mul_zero]

theorem IsExtremal.of_tendsto {X : ℕ → EquivariantFiltrationPair a} (h : ∀ n, (X n).IsExtremal)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.IsExtremal := by
  have hd : Tendsto (fun n => dist ((X n).coordinateSetoid OnePoint.infty) (Y.coordinateSetoid OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => dist_coordinate_le_average _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := S_le_add_mul_dist hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [S_le_add_mul_dist hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem IsExtremal.of_affine_compatible {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : X.IsExtremal) (hd : d.AffineCompatible X X') :
    X'.IsExtremal := by
  refine extremal_of_le_S (d.toDimensionPreservingMap.mass2.trans hM) ?_
  rw [hd.coordinateSetoid, EquivariantDimensionMap.toFiltration3, FiniteRankModel.DimensionPreservingMap.normOf_transfer]
  exact h.ge.trans (S_le_of_affine_compatible hM hd)

theorem extremal_transfer_iff (i : EquivariantEmbedding a b) : (X.transfer3 i).IsExtremal ↔ X.IsExtremal := by
  rw [extremal_iff_S_eq, extremal_iff_S_eq, transfer_S hM, transfer_projective_coordinate, EquivariantEmbedding.toFiltration3, norm_mapFiltration i.hom (i.size2 Unit)]

theorem IsExtremal.dualValuation (h : X.IsExtremal) : X.dualValuation.IsExtremal := by
  obtain ⟨γ, hγ⟩ := exists_gl_dual_coordinates (K := K) (p := p)
  rw [extremal_iff_S_eq, dual_S hM, hγ, X.norm_coordinate_eq (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem IsExtremal.upper_companion (h : X.IsExtremal) (ι) : (X.upper_companion ι).IsExtremal := by
  obtain ⟨g, hg⟩ := exists_action_upper_companion_coords (a := a) ι
  rw [extremal_iff_S_eq, reindex_S hM, hg, GroupAction2.toFiltration3, norm_mapFiltration (a.hom g) (a.size2 g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem IsCompatibleSum.coordinate_norm_sq_of_orthogonal (h : IsCompatibleSum X Y Z) (h0 : EquivariantFiltrationPair.pairing4 X Y = 0) (s) :
    norm2 (Z.coordinateSetoid s) ^ 2 = norm2 (X.coordinateSetoid s) ^ 2 + norm2 (Y.coordinateSetoid s) ^ 2 := by
  rw [h.coordinateSetoid, normOf_box_sq, h.1.gram_coordinate_eq_zero h0 s s]
  ring

theorem IsExtremal.sum2 (h : IsCompatibleSum X Y Z) (h0 : pairing4 X Y = 0) (hX : X.IsExtremal) (hY : Y.IsExtremal) :
    Z.IsExtremal := by
  obtain ⟨xWitness, hXWitness⟩ := hX.exists_weighted_realization
  obtain ⟨yWitness, hYWitness⟩ := hY.exists_weighted_realization
  refine extremal_of_le_S_sq hM ?_
  rw [IsCompatibleSum.coordinate_norm_sq_of_orthogonal h h0, S_eq_projectiveStarNorm, projectiveStarNorm_eq_norm, ← card_projective_image_sub_two (K := K)]
  simpa only [h.coordinateSetoid] using
    hXWitness.norm_limit_sq_orthogonal_box_ge hYWitness X.opposite_projective_coordinates Y.opposite_projective_coordinates three_le_card_projective_image fun _ _ _ _ => h.1.gram_coordinate_eq_zero h0 _ _

theorem IsExtremal.coordinateSubmodule (h : IsCompatibleSum X Y Z) (h0 : pairing4 X Y = 0) (hDataZ : Z.IsExtremal) : X.IsExtremal := by
  have key := fiber_norm_sq_le_add_opposite_family (p := p) (z := fun v => X.coordinateSetoid (Function.invFun (embed2 p) v)) hM
      Y.opposite_projective_coordinates
    (by have := three_le_card_projective_image (K := K) (p := p); omega) (fun _ _ _ _ => h.1.gram_coordinate_eq_zero h0 _ _)
        OnePoint.infty
  simp only [← h.coordinateSetoid, card_projective_image_sub_two] at key
  change projectiveStarNorm Z.coordinateSetoid ^ 2 ≤ projectiveStarNorm X.coordinateSetoid ^ 2 + _ at key
  rw [← S_eq_projectiveStarNorm, ← S_eq_projectiveStarNorm, (extremal_iff_S_eq Z).1 hDataZ, mul_pow, IsCompatibleSum.coordinate_norm_sq_of_orthogonal h h0] at key
  exact extremal_of_le_S_sq hM (by linarith)

theorem extremal_of_vectorStarNorm_sq_ge (h : (p ^ 2 + 1) * norm2 (X.f 0) ^ 2 ≤ X.doubleLowerThreshold) : X.IsExtremal := by
  refine extremal_of_le_S_sq hM ?_
  rw [vectorStarNorm_sq_eq hM] at h
  rw [coordinate_norm_sq_of_orthogonal]
  nlinarith

theorem IsExtremalWitness.of_affine_compatible {d : EquivariantDimensionMap a b} {P : EquivariantFiltrationPair a} {X' P' : EquivariantFiltrationPair b} (h : IsExtremalWitness X P) (hX :
    d.AffineCompatible X X')
    (hP : d.AffineCompatible P P') : IsExtremalWitness X' P' := by
  have hP' := h.hPreservesExtremal2.of_affine_compatible hM hP
  refine ⟨(hX.realizations_compatible hP h.compat).1, hP', le_antisymm (S_le_scaled_coordinate_dist (d.toDimensionPreservingMap.mass2.trans hM) X' hP')
      ?_⟩
  have hg : importedHeightGapProof X' P' ≤ importedHeightGapProof X P := by
    rw [importedHeightGapProof, importedHeightGapProof, hX.coordinateSetoid, hP.coordinateSetoid, EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, ← FiniteRankModel.DimensionPreservingMap.transfer_smul, ←
        FiniteRankModel.DimensionPreservingMap.transfer_smul]
    exact (d.toDimensionPreservingMap.lipschitz_one_transfer.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (S_le_of_affine_compatible hM hX))

end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
