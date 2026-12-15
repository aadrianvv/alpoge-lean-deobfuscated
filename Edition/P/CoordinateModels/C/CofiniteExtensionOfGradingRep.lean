/- Reading edition
Extends a representation from finitely generated submodules to cofinite ones by adding a
tail correction, then verifies modularity and Gram identities so the extension satisfies
the grading representation axioms.
-/

module
public import P.CoordinateModels.F.FiniteBlockProjectionAndGramIdentities
public import P.CoordinateModels.M.ModularEmbeddingConsequences
import P.CoordinateModels.L.LowBlockPolarPairEstimates
import P.PrimeCoordinates.D.DigitPartitionConesAndOppositeFiltrations

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

structure withinBounds (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : isWindowWeight p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < logInner p γ γ

namespace Scheme2
variable (S : Scheme2 D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def tailPart (m d : ℕ) : W.M.F :=
  coneSum (Finset.range d) (fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) ⊞₂
    lam • indexElement W (initialCoordSet (p ^ (m + 1)) ι d)

open Classical in
def extendedRep (N : Condition p m) : W.M.F :=
  if N.FG then S.finiteBlockFiltration γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → basisVector l ∈ N then S.finiteBlockFiltration γ ι (N ⊓ low p m h.choose) ⊞₂ S.tailPart γ lam ι m h.choose else 0

variable {γ lam ι} {N C : Condition p m} {d : ℕ}
theorem extendedRep_of_fg (h : N.FG) : S.extendedRep γ lam ι N = S.finiteBlockFiltration γ ι N := ite_eq_left h

variable [W.IsDense] (ok : withinBounds p γ lam)
include ok

open MixedLift LowBlockEstimates

omit ok in
private theorem tailSum_polar_fixed (hγ : isWindowWeight p γ) (m d : ℕ) :
    InFixedPolar (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) ∧
      Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) :=
  box_sum_polar_fixed_initial (fun l => co_mem S hγ (nondegenerate_basis l) lam) d

private theorem tail_props_aux (m d : ℕ) : Filtration2.IsOpposite (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) ∧
    InFixedPolar (S.tailPart γ lam ι m d) ∧ SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.tailPart γ lam ι m d) ∧
    ∀ u, SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) u → lam * pairing2 u (partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d))) ≤
      pairing2 u (S.finiteBlockFiltration γ ι (low p m d)) +
        pairing2 u (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) →
      Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.tailSum_polar_fixed (lam := lam) (ι := ι) ok.pf m d
  have := opposite_of_add_eq_smul_top (B := .copySupport (initialCoordSet (p ^ (m + 1)) ι d)) ⟨cN, copySupport_on_iff2.2 (cF.supported_on_of_depends_on (restrict_dependsOn _))⟩
    (copySupport_on_iff2.2 (block_element_supported_initial S ok.pf le_rfl)) (low_box_complement_eq_partition S ok.pf ok.le d)
  simpa only [tailPart, copySupport_neg2, copySupport_on_iff2, copySupport_top] using this

theorem tail_props (m d : ℕ) : Filtration2.IsOpposite (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) ∧ InFixedPolar (S.tailPart γ lam ι m d) ∧
    SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.tailPart γ lam ι m d) :=
  (S.tail_props_aux ok m d).imp_right fun h => h.imp_right And.left

theorem cancels_of_le_low (h : N ≤ low p m d) :
    Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) (S.finiteBlockFiltration γ ι N) := by
  refine (S.tail_props_aux ok m d).2.2.2 _ (block_element_supported_initial S ok.pf h) ?_
  rw [inner_comm, S.gram_initial_partition_finiteBlock ok.pf h, S.gram_finiteBlockFiltration_low ok.pf ok.pf h, ← mul_assoc, ← integral_self_add_complement ok.pf ok.le, add_mul]
  exact add_le_add_right (log_index_mul_pairing_le_gram S ok.pf h) _

private theorem extendedRep_step_succ (h : basisVector d ∈ C) : S.finiteBlockFiltration γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.tailPart γ lam ι m (d + 1) =
    S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  have hLow := polar_fixed_pair_generator_complement S ok.pf ok.le (nondegenerate_basis (ι := ι) (m := m) d)
  have f₁ := block_element_fixed_initial (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.tailSum_polar_fixed (lam := lam) (ι := ι) ok.pf m d).2
  have hInf := block_element_supported_initial (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have hSupported := (S.tailSum_polar_fixed (lam := lam) (ι := ι) ok.pf m (d + 1)).2.supported_on_of_depends_on (restrict_dependsOn _)
  have flat : HasCommonFlatCone (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m)) :=
    hasCommonFlatCone_of_indep (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ => co_mem S ok.pf (nondegenerate_basis l) lam
  have hBoxSupp := (((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ f₂).supported_on_of_depends_on (restrict_dependsOn _)).mono
    ((initial_coord_set_succ _ d).ge.trans' Finset.subset_union_left)
  have hSmulMono := ((supported_on_closed_subcone _).1.smul lam _ ((partitionElement_fixedByStabilizer (W := W) ⟨_, restrict_dependsOn _⟩).supported_on_of_depends_on (restrict_dependsOn _))).mono
    ((initial_coord_set_succ (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [tailPart, tailPart, box_assoc_smul_index_element hInf hSupported, box_assoc_smul_index_element (f₁.supported_on_of_depends_on (restrict_dependsOn _)) (f₂.supported_on_of_depends_on (restrict_dependsOn _)),
    inf_low_succ_of_basis_mem h, block_element_span_basis_sup S ok.pf inf_le_right, Finset.range_add_one, flat.insert2 Finset.notMem_range_self,
    (indep_product_formulas (indep_basis_initial d) hLow.outputNode hLow.polarRight hLow.box hLow.fix hLow.fix' f₁ f₂).2.2,
    S.generator_box_co_eq_smul_partition ok.pf ok.le (nondegenerate_basis d), partition_basis_eq_pair, box_comm (lam • partitionValue W _), ← box_assoc_smul_index_element hBoxSupp hSmulMono, ← smul_box,
    initial_coord_set_succ, ← indexElement_eq_box_union (initial_disjoint_next_pair _ d)]

private theorem extendedRep_stable (h : ∀ l, d ≤ l → basisVector l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.finiteBlockFiltration γ ι (C ⊓ low p m d') ⊞₂ S.tailPart γ lam ι m d' = S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.extendedRep_step_succ ok (h d' hd), ih]

theorem extendedRep_eq (h : ∀ l, d ≤ l → basisVector l ∈ C) :
    S.extendedRep γ lam ι C = S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → basisVector l ∈ C := ⟨d, h⟩
  rw [extendedRep, ite_eq_right (isCofinite.not_fg (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.extendedRep_stable ok ex.choose_spec (le_max_left _ d), S.extendedRep_stable ok h (le_max_right _ d)]

theorem extendedRep_polar_supported (h : isTame N) :
    InFixedPolar (S.extendedRep γ lam ι N) ∧ ∃ d, SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.extendedRep γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
    rw [S.extendedRep_of_fg h]
    exact ⟨(S.finiteBlockFiltration_properties ok.pf h).1, d, block_element_supported_initial S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨of_equiv2, outputNode, on⟩ := S.tail_props (ι := ι) ok m d
    rw [S.extendedRep_eq ok hd]
    refine ⟨?_, d, (supported_on_closed_subcone _).1.box _ (block_element_supported_initial S ok.pf inf_le_right) _ on⟩
    simpa using (polar_box_smul_opposites of_equiv2 ⟨(S.finiteBlockFiltration_properties ok.pf (low_fg d)).1, _, block_element_supported_initial S ok.pf le_rfl⟩ ⟨outputNode, _, on⟩
      (S.finiteBlockFiltration_properties ok.pf (fg_of_le (low_fg d) inf_le_right)).1 (S.cancels_of_le_low ok inf_le_right) 1).2

private theorem lowSum_add_eq_zero (m d : ℕ) : S.tailPart γ lam ι m d ⊞₂ S.finiteBlockFiltration γ ι (low p m d) = 0 := (S.tail_props ok m d).1.symm

private theorem orthogonal_of_le_low (h : N ≤ low p m d) :
    MetricCone.Orthogonal2 (S.tailPart γ lam ι m d) (S.finiteBlockFiltration γ ι (low p m d)) (S.finiteBlockFiltration γ ι N) :=
  ((S.tail_props ok m d).1.compatible_iff_params_ok.1 (S.cancels_of_le_low ok h)).symm

private theorem gram_fg_tail (h : N ≤ low p m d) : pairing2 (S.finiteBlockFiltration γ ι N) (S.tailPart γ lam ι m d) = -(logInner p γ γ * logRelIndex N ⊥) := by
  rw [← S.gram_finiteBlockFiltration_low ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.orthogonal_of_le_low ok h)

omit ok [W.IsDense] in
private theorem exists_low_bound (hN : N.FG) (hC : isCofinite C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → basisVector l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (low_mono (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem exists_common_tail {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    ∃ d, (∀ l, d ≤ l → basisVector l ∈ C) ∧ ∀ l, d ≤ l → basisVector l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem mod_fg_cofinite (hN : N.FG) (hC : isCofinite C) :
    S.extendedRep γ lam ι N ⊞₂ S.extendedRep γ lam ι C = S.extendedRep γ lam ι (N ⊔ C) ⊞₂ S.extendedRep γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, eventually_low_gap_top⟩ := exists_low_bound hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.extendedRep_of_fg hN, S.extendedRep_of_fg (fg_of_le hN inf_le_left), S.extendedRep_eq ok eventually_low_gap_top,
    S.extendedRep_eq ok fun l hl => Submodule.mem_sup_right (eventually_low_gap_top l hl), sup_inf_assoc_of_le _ hd,
    ← MetricCone.Orthogonal2.box_assoc2 (S.lowSum_add_eq_zero ok m d) (S.orthogonal_of_le_low ok hd) (S.orthogonal_of_le_low ok inf_le_right),
    S.box_finiteBlock_eq_sup_inf ok.pf hN (fg_of_le (low_fg d) inf_le_right), inf, box_comm (S.finiteBlockFiltration γ ι (N ⊔ _)),
    MetricCone.Orthogonal2.box_assoc2 (S.lowSum_add_eq_zero ok m d) (S.orthogonal_of_le_low ok (inf_le_left.trans hd)) (S.orthogonal_of_le_low ok sup), box_comm]

private theorem mod_cofinite {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    S.extendedRep γ lam ι C ⊞₂ S.extendedRep γ lam ι C' = S.extendedRep γ lam ι (C ⊔ C') ⊞₂ S.extendedRep γ lam ι (C ⊓ C') := by
  obtain ⟨d, eventually_low_gap_top, hApprox8⟩ := exists_common_tail hC hC'
  have of_equiv2 := S.lowSum_add_eq_zero (ι := ι) ok m d
  have two : ∀ {A A' : Condition p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.finiteBlockFiltration γ ι A ⊞₂ S.tailPart γ lam ι m d) ⊞₂ (S.finiteBlockFiltration γ ι A' ⊞₂ S.tailPart γ lam ι m d) =
        (S.finiteBlockFiltration γ ι A ⊞₂ S.finiteBlockFiltration γ ι A') ⊞₂ (S.tailPart γ lam ι m d ⊞₂ S.tailPart γ lam ι m d) := fun hA hA' =>
    (SupportedStabilizerProjections.box_interchange_of_orthogonal of_equiv2 of_equiv2 (S.orthogonal_of_le_low ok hA) (S.orthogonal_of_le_low ok hA') (S.orthogonal_of_le_low ok hA) (S.orthogonal_of_le_low ok hA')
      (compatible_self_of_box_eq_zero of_equiv2)).symm
  rw [S.extendedRep_eq ok eventually_low_gap_top, S.extendedRep_eq ok hApprox8, S.extendedRep_eq ok fun l hl => Submodule.mem_sup_left (eventually_low_gap_top l hl),
    S.extendedRep_eq ok fun l hl => Submodule.mem_inf.2 ⟨eventually_low_gap_top l hl, hApprox8 l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, sup_inf_low_of_tail_mem eventually_low_gap_top hApprox8, inf_inf_distrib_right,
    S.box_finiteBlock_eq_sup_inf ok.pf (fg_of_le (low_fg d) inf_le_right) (fg_of_le (low_fg d) inf_le_right)]

private theorem gram_fg_cofinite (hN : N.FG) (hC : isCofinite C) :
    pairing2 (S.extendedRep γ lam ι N) (S.extendedRep γ lam ι C) = -(logInner p γ γ * logRelIndex N C) := by
  obtain ⟨d, hd, eventually_low_gap_top⟩ := exists_low_bound hN hC
  rw [S.extendedRep_of_fg hN, S.extendedRep_eq ok eventually_low_gap_top,
    MetricCone.Orthogonal2.inner_box_left_of_compatible (S.lowSum_add_eq_zero ok m d) (S.orthogonal_of_le_low ok inf_le_right) (S.orthogonal_of_le_low ok hd), S.gram_fg_tail ok hd,
    S.gram_finiteBlock_eq_inf ok.pf hN (fg_of_le (low_fg d) inf_le_right), log_index_eq_sub_of_fg hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem gram_cofinite {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    pairing2 (S.extendedRep γ lam ι C) (S.extendedRep γ lam ι C') = logInner p γ γ * logRelIndex ⊤ (C ⊔ C') := by
  obtain ⟨d, eventually_low_gap_top, hApprox8⟩ := exists_common_tail hC hC'
  have of_equiv2 := S.lowSum_add_eq_zero (ι := ι) ok m d
  have fg : ∀ A : Condition p m, (A ⊓ low p m d).FG := fun _ => fg_of_le (low_fg d) inf_le_right
  have par : ∀ A : Condition p m, MetricCone.Orthogonal2 (S.tailPart γ lam ι m d) (S.finiteBlockFiltration γ ι (low p m d)) (S.finiteBlockFiltration γ ι (A ⊓ low p m d)) :=
    fun _ => S.orthogonal_of_le_low ok inf_le_right
  have self : pairing2 (S.tailPart γ lam ι m d) (S.tailPart γ lam ι m d) = logInner p γ γ * logRelIndex (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (compatible_self_of_box_eq_zero of_equiv2), inner_comm, S.gram_fg_tail ok le_rfl, neg_neg]
  rw [S.extendedRep_eq ok eventually_low_gap_top, S.extendedRep_eq ok hApprox8, MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (par C') ((par C).box of_equiv2 (compatible_self_of_box_eq_zero of_equiv2)),
    inner_comm, inner_comm (_ ⊞₂ _), MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (par C) (par C'), MetricCone.Orthogonal2.inner_box_left_of_compatible of_equiv2 (par C) (compatible_self_of_box_eq_zero of_equiv2),
    self, inner_comm (S.tailPart γ lam ι m d), S.gram_fg_tail ok inf_le_right, S.gram_fg_tail ok inf_le_right,
    S.gram_finiteBlock_eq_inf ok.pf (fg C') (fg C), log_index_top_eq_sub_of_tail_mem fun l hl => Submodule.mem_sup_left (eventually_low_gap_top l hl), sup_inf_low_of_tail_mem eventually_low_gap_top hApprox8,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (logIndex_sup_inf (fg C) (fg C'))]
  ring

theorem extendedRep_valid : IsModularEmbedding m (logInner p γ γ) (S.extendedRep γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.extendedRep_of_fg Submodule.fg_bot).trans (S.finiteBlockFiltration_bot ok.pf)
  top := by
    rw [S.extendedRep_eq ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.tail_props ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.extendedRep_of_fg hN, S.extendedRep_of_fg hN', S.extendedRep_of_fg (hN.sup hN'), S.extendedRep_of_fg (fg_of_le hN inf_le_left), S.box_finiteBlock_eq_sup_inf ok.pf hN hN']
    · exact S.mod_fg_cofinite ok hN hN'
    · rw [box_comm, sup_comm, inf_comm, S.mod_fg_cofinite ok hN' hN]
    · exact S.mod_cofinite ok hN hN'
  gram_fg_fg N N' hN hN' := by rw [S.extendedRep_of_fg hN, S.extendedRep_of_fg hN', S.gram_finiteBlock_eq_inf ok.pf hN hN']
  gram_fg_cofinite N C hN hC := S.gram_fg_cofinite ok hN hC
  gram_cofinite_cofinite C C' hC hC' := S.gram_cofinite ok hC hC'

end Scheme2
end AuxiliaryTheory.CoordinateModels
