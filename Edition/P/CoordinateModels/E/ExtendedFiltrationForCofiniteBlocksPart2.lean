/- Reading edition
Extends a filtration assignment from finitely generated blocks to cofinite ones by adding
a tail term, then verifies modularity and Gram identities combining tail properties with
log relative indices.
-/

module
public import P.CoordinateModels.F.FiniteBlockFiltrationLatticePart2
public import P.CoordinateModels.T.TameSubmoduleFiltrationLawsPart2
import P.CoordinateModels.L.LowBlockFiltrationEstimatesPart2
import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamiliesPart2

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
    if h : ∃ d, ∀ l, d ≤ l → basisVector l ∈ N then
      S.finiteBlockFiltration γ ι (N ⊓ low p m h.choose) ⊞₂ S.tailPart γ lam ι m h.choose else 0

variable {γ lam ι} {N C : Condition p m} {d : ℕ}

theorem extendedRep_of_fg (h : N.FG) : S.extendedRep γ lam ι N = S.finiteBlockFiltration γ ι N := by
  simp [extendedRep, h]

variable [W.IsDense] (ok : withinBounds p γ lam)
include ok

open MixedLift LowBlockEstimates

private theorem tail_props_aux (m d : ℕ) : Filtration2.IsOpposite (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) ∧
    InFixedPolar (S.tailPart γ lam ι m d) ∧ SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.tailPart γ lam ι m d) ∧
    ∀ u, SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) u → lam * pairing2 u (partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d))) ≤
      pairing2 u (S.finiteBlockFiltration γ ι (low p m d)) +
        pairing2 u (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) →
      Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) u := by
  obtain ⟨hN, hF⟩ := box_sum_polar_fixed_initial (fun l => co_mem S ok.pf (nondegenerate_basis (ι := ι) (m := m) l) lam) d
  have c := opposite_of_add_eq_smul_top (B := SignedDigitExpansion.copySupport (initialCoordSet (p ^ (m + 1)) ι d))
    ⟨hN, copySupport_on_iff2.2 (hF.supported_on_of_depends_on (restrict_dependsOn _))⟩ (copySupport_on_iff2.2 (block_element_supported_initial S ok.pf le_rfl))
    (low_box_complement_eq_partition S ok.pf ok.le d)
  simp only [copySupport_on_iff2, copySupport_neg2] at c
  exact c

theorem tail_props (m d : ℕ) : Filtration2.IsOpposite (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) ∧
    InFixedPolar (S.tailPart γ lam ι m d) ∧ SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.tailPart γ lam ι m d) :=
  let ⟨o, n, l, _⟩ := S.tail_props_aux ok m d
  ⟨o, n, l⟩

theorem cancels_of_le_low (h : N ≤ low p m d) :
    Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) (S.finiteBlockFiltration γ ι N) := by
  refine (S.tail_props_aux ok m d).2.2.2 _ (block_element_supported_initial S ok.pf h) ?_
  have e := integral_self_add_complement ok.pf ok.le
  have hc := log_index_mul_pairing_le_gram S ok.pf (lam := lam) (ι := ι) h
  rw [inner_comm, gram_initial_partition_finiteBlock S ok.pf h, gram_finiteBlock_eq_inf S ok.pf (fg_of_le (low_fg d) h) (low_fg d),
    inf_eq_left.2 h]
  linarith [congrArg (· * logRelIndex N ⊥) e]

private theorem extendedRep_step_succ (h : basisVector d ∈ C) :
    S.finiteBlockFiltration γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.tailPart γ lam ι m (d + 1) =
      S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  have hγ := ok.pf
  have e := initial_coord_set_succ (ι := ι) (p ^ (m + 1)) d
  have sub : initialCoordSet (p ^ (m + 1)) ι d ⊆ initialCoordSet (p ^ (m + 1)) ι (d + 1) := e ▸ Finset.subset_union_left
  have hSingletonRestriction : SupportedOn (initialCoordSet (p ^ (m + 1)) ι (d + 1)) (partitionValue W (restrictTo (pairIndexImage (p ^ (m + 1)) ι {d}))) :=
    (copySupport_on_iff2.1 (SignedDigitExpansion.on_top (SignedDigitExpansion.copySupport _)).1).mono (e ▸ Finset.subset_union_right)
  have hInfLowBound := block_element_supported_initial S hγ (ι := ι) (inf_le_right : C ⊓ low p m d ≤ _)
  have hLambdaFamily := box_sum_polar_fixed_initial (fun l => co_mem S hγ (nondegenerate_basis (ι := ι) (m := m) l) lam)
  have hDSpec := (hLambdaFamily d).2.supported_on_of_depends_on (restrict_dependsOn _)
  unfold tailPart
  rw [box_assoc_smul_index_element (block_element_supported_initial S hγ inf_le_right) ((hLambdaFamily (d + 1)).2.supported_on_of_depends_on
      (restrict_dependsOn _)), box_assoc_smul_index_element hInfLowBound hDSpec, indexElement_eq_box_union (initial_disjoint_next_pair _ d), ← initial_coord_set_succ,
    smul_box, box_assoc_smul_index_element (((supported_on_closed_subcone _).1.box _ (hInfLowBound.mono sub) _ (hDSpec.mono sub)))
      ((supported_on_closed_subcone _).1.smul _ _ hSingletonRestriction)]
  congr 1
  have du := polar_fixed_pair_generator_complement S hγ ok.le (nondegenerate_basis (ι := ι) (m := m) d)
  obtain ⟨𝒦, hK, mem⟩ := hasCommonFlatCone_of_indep (s := Finset.range (d + 1))
    (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ => co_mem S hγ (nondegenerate_basis l) lam
  rw [inf_low_succ_of_basis_mem h, block_element_span_basis_sup S hγ inf_le_right, Finset.range_add_one,
    finset_box_sum_insert_of_flat hK Finset.notMem_range_self (Finset.range_add_one ▸ mem),
    (indep_product_formulas (indep_basis_initial d) du.outputNode du.polarPrime du.box du.fix du.fix' (block_element_fixed_initial S hγ inf_le_right)
      (hLambdaFamily d).2).2.2,
    S.generator_box_co_eq_smul_partition hγ ok.le (nondegenerate_basis d), partition_basis_eq_pair, box_comm]

private theorem extendedRep_stable (h : ∀ l, d ≤ l → basisVector l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.finiteBlockFiltration γ ι (C ⊓ low p m d') ⊞₂ S.tailPart γ lam ι m d' =
      S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (S.extendedRep_step_succ ok (h k hk)).trans ih

theorem extendedRep_eq (h : ∀ l, d ≤ l → basisVector l ∈ C) :
    S.extendedRep γ lam ι C = S.finiteBlockFiltration γ ι (C ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  have hex : ∃ d, ∀ l, d ≤ l → basisVector l ∈ C := ⟨d, h⟩
  unfold extendedRep
  split_ifs with h₁
  · exact absurd h₁ (isCofinite.not_fg (eventually_atTop.2 hex))
  rw [← S.extendedRep_stable ok hex.choose_spec (le_max_left _ d), S.extendedRep_stable ok h (le_max_right _ d)]

theorem extendedRep_polar_supported (h : isTame N) :
    InFixedPolar (S.extendedRep γ lam ι N) ∧ ∃ d, SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.extendedRep γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
    rw [S.extendedRep_of_fg h]
    exact ⟨(S.finiteBlockFiltration_properties ok.pf h).1, d, block_element_supported_initial S ok.pf hd⟩
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  obtain ⟨lowWitness, outputNode, on⟩ := S.tail_props ok (ι := ι) m d
  have s := polar_box_smul_opposites lowWitness ⟨(S.finiteBlockFiltration_properties ok.pf (low_fg d)).1, _, block_element_supported_initial S ok.pf le_rfl⟩
    ⟨outputNode, _, on⟩ (S.finiteBlockFiltration_properties ok.pf (fg_of_le (low_fg d) inf_le_right)).1
    (S.cancels_of_le_low ok (N := N ⊓ low p m d) inf_le_right) 1
  simp only [one_smul] at s
  rw [S.extendedRep_eq ok hd]
  exact ⟨s.2, d, (supported_on_closed_subcone _).1.box _ (block_element_supported_initial S ok.pf inf_le_right) _ on⟩

private theorem lowSum_add_eq_zero (m d : ℕ) : S.tailPart γ lam ι m d ⊞₂ S.finiteBlockFiltration γ ι (low p m d) = 0 :=
  (box_comm _ _).trans (S.tail_props ok m d).1

private theorem orthogonal_of_le_low (h : N ≤ low p m d) :
    MetricCone.Orthogonal2 (S.tailPart γ lam ι m d) (S.finiteBlockFiltration γ ι (low p m d)) (S.finiteBlockFiltration γ ι N) :=
  Orthogonal2.symm (((S.tail_props ok m d).1.compatible_iff_inner_add_eq_zero _).1 (S.cancels_of_le_low ok h))

private theorem gram_fg_tail (h : N ≤ low p m d) :
    pairing2 (S.finiteBlockFiltration γ ι N) (S.tailPart γ lam ι m d) = -(logInner p γ γ * logRelIndex N ⊥) := by
  have := S.orthogonal_of_le_low ok (ι := ι) h
  rw [MetricCone.Orthogonal2, gram_finiteBlockFiltration_low S ok.pf ok.pf h] at this
  linarith

omit ok [W.IsDense] in
private theorem exists_low_bound (hN : N.FG) (hC : isCofinite C) :
    ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → basisVector l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (low_mono (le_max_left _ _)),
    fun l hl => hd' l ((le_max_right _ _).trans hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem exists_common_tail {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    ∃ d, (∀ l, d ≤ l → basisVector l ∈ C) ∧ ∀ l, d ≤ l → basisVector l ∈ C' := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 (hC.and hC')
  exact ⟨d, fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem mod_fg_cofinite (hN : N.FG) (hC : isCofinite C) :
    S.extendedRep γ lam ι N ⊞₂ S.extendedRep γ lam ι C = S.extendedRep γ lam ι (N ⊔ C) ⊞₂ S.extendedRep γ lam ι (N ⊓ C) := by
  obtain ⟨d, hDownFirstMomentZero, hLowBound4⟩ := exists_low_bound hN hC
  have o := S.lowSum_add_eq_zero ok (ι := ι) m d
  have par := fun {B : Condition p m} (hB : B ≤ low p m d) => S.orthogonal_of_le_low ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have e : N ⊓ (C ⊓ low p m d) = N ⊓ C := by
    rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hDownFirstMomentZero)]
  rw [S.extendedRep_of_fg hN, S.extendedRep_eq ok hLowBound4, S.extendedRep_eq ok fun l hl => le_sup_right (a := N) (hLowBound4 l hl),
    S.extendedRep_of_fg (fg_of_le hN inf_le_left), sup_inf_assoc_of_le _ hDownFirstMomentZero, ← Orthogonal2.box_assoc2 o (par hDownFirstMomentZero) (par hA),
    box_finiteBlock_eq_sup_inf S ok.pf hN (fg_of_le (low_fg d) hA), e]
  conv_rhs => rw [box_comm, ← Orthogonal2.box_assoc2 o (par (inf_le_left.trans hDownFirstMomentZero)) (par (sup_le hDownFirstMomentZero hA))]
  rw [box_comm (S.finiteBlockFiltration γ ι (N ⊓ C))]

private theorem mod_cofinite {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    S.extendedRep γ lam ι C ⊞₂ S.extendedRep γ lam ι C' = S.extendedRep γ lam ι (C ⊔ C') ⊞₂ S.extendedRep γ lam ι (C ⊓ C') := by
  obtain ⟨d, h, h'⟩ := exists_common_tail hC hC'
  have o := S.lowSum_add_eq_zero ok (ι := ι) m d
  have par := fun {B : Condition p m} (hB : B ≤ low p m d) => S.orthogonal_of_le_low ok (ι := ι) hB
  have hLowPair := fun {A A' : Condition p m} (hA : A ≤ low p m d) (hA' : A' ≤ low p m d) =>
    SupportedStabilizerProjections.box_interchange_of_orthogonal o o (par hA) (par hA') (par hA) (par hA') (compatible_self_of_box_eq_zero o)
  rw [S.extendedRep_eq ok h, S.extendedRep_eq ok h', S.extendedRep_eq ok fun l hl => le_sup_left (b := C') (h l hl),
    S.extendedRep_eq ok fun l hl => Submodule.mem_inf.2 ⟨h l hl, h' l hl⟩, sup_inf_low_of_tail_mem h h',
    inf_inf_distrib_right,
    ← hLowPair inf_le_right inf_le_right,
    box_finiteBlock_eq_sup_inf S ok.pf (fg_of_le (low_fg d) inf_le_right) (fg_of_le (low_fg d) inf_le_right),
    hLowPair (sup_le inf_le_right inf_le_right) (inf_le_left.trans inf_le_right)]

private theorem gram_fg_cofinite (hN : N.FG) (hC : isCofinite C) :
    pairing2 (S.extendedRep γ lam ι N) (S.extendedRep γ lam ι C) = -(logInner p γ γ * logRelIndex N C) := by
  obtain ⟨d, hDownFirstMomentZero, hLowBound4⟩ := exists_low_bound hN hC
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  rw [S.extendedRep_of_fg hN, S.extendedRep_eq ok hLowBound4, Orthogonal2.inner_box_left_of_compatible (S.lowSum_add_eq_zero ok m d) (S.orthogonal_of_le_low ok hA)
      (S.orthogonal_of_le_low ok hDownFirstMomentZero), gram_finiteBlock_eq_inf S ok.pf hN (fg_of_le (low_fg d) hA), S.gram_fg_tail ok hDownFirstMomentZero,
    log_index_eq_sub_of_fg hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hDownFirstMomentZero)]
  ring

omit ok [W.IsDense] in
private theorem gram_box_expand_of_orthogonal {n n' x y : W.M.F} (o : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    pairing2 (x ⊞₂ n) (y ⊞₂ n) = pairing2 x y + pairing2 x n + pairing2 y n + pairing2 n n := by
  rw [Orthogonal2.inner_box_left_of_compatible o hy (hx.box o (compatible_self_of_box_eq_zero o)), inner_comm (x ⊞₂ n) y, Orthogonal2.inner_box_left_of_compatible o hx hy,
    inner_comm (x ⊞₂ n) n, Orthogonal2.inner_box_left_of_compatible o hx (compatible_self_of_box_eq_zero o), inner_comm n x, inner_comm y x]
  ring

private theorem gram_cofinite {C' : Condition p m} (hC : isCofinite C) (hC' : isCofinite C') :
    pairing2 (S.extendedRep γ lam ι C) (S.extendedRep γ lam ι C') = logInner p γ γ * logRelIndex ⊤ (C ⊔ C') := by
  obtain ⟨d, h, h'⟩ := exists_common_tail hC hC'
  have o := S.lowSum_add_eq_zero ok (ι := ι) m d
  have par := fun {B : Condition p m} (hB : B ≤ low p m d) => S.orthogonal_of_le_low ok (ι := ι) hB
  have hA : C ⊓ low p m d ≤ low p m d := inf_le_right
  have hA' : C' ⊓ low p m d ≤ low p m d := inf_le_right
  have fg := fun {B : Condition p m} (hB : B ≤ low p m d) => fg_of_le (low_fg d) hB
  have mod := congrArg (logInner p γ γ * ·) (logIndex_sup_inf (fg hA) (fg hA'))
  rw [S.extendedRep_eq ok h, S.extendedRep_eq ok h', gram_box_expand_of_orthogonal o (par hA) (par hA'), gram_finiteBlock_eq_inf S ok.pf (fg hA) (fg hA'),
    S.gram_fg_tail ok hA, S.gram_fg_tail ok hA', inner_self, ← (norm_inner_dist_of_box_eq_zero o).1, (S.finiteBlockFiltration_properties ok.pf (low_fg d)).2.2,
    log_index_top_eq_sub_of_tail_mem fun l hl => le_sup_left (b := C') (h l hl), sup_inf_low_of_tail_mem h h']
  linarith

theorem extendedRep_valid : IsModularEmbedding m (logInner p γ γ) (S.extendedRep γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.extendedRep_of_fg Submodule.fg_bot).trans (S.finiteBlockFiltration_bot ok.pf)
  top := by
    rw [S.extendedRep_eq ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq, box_comm]
    exact S.lowSum_add_eq_zero ok m 0
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.extendedRep_of_fg hN, S.extendedRep_of_fg hN', S.extendedRep_of_fg (hN.sup hN'), S.extendedRep_of_fg (fg_of_le hN inf_le_left)]
      exact box_finiteBlock_eq_sup_inf S ok.pf hN hN'
    · exact S.mod_fg_cofinite ok hN hN'
    · rw [box_comm, sup_comm, inf_comm]
      exact S.mod_fg_cofinite ok hN' hN
    · exact S.mod_cofinite ok hN hN'
  gram_fg_fg N N' hN hN' := by rw [S.extendedRep_of_fg hN, S.extendedRep_of_fg hN', gram_finiteBlock_eq_inf S ok.pf hN hN']
  gram_fg_cofinite _ _ := S.gram_fg_cofinite ok
  gram_cofinite_cofinite _ _ := S.gram_cofinite ok

end Scheme2
end AuxiliaryTheory.CoordinateModels
