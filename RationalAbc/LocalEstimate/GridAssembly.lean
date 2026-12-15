import RationalAbc.LocalEstimate.GridInputs

/-!
# Assembling a grid action from one-slot approximations

Project 11, P.M83425. Take a single ordered product over the slots.
From cell k to k′, P.M13836:87–89 gives the slot degree
(k β − k′ β) p^(j β) in its own coordinate. The inverse has the same
degree constraint, since the one-slot hypothesis controls both actions.

For integer arguments the proof changes one coordinate of the twist
at a time. Only a slot in the selected finite set can contribute an
error. The uniform bound charges every slot anyway. A common upper
bound C on the single-slot constants yields the natural numerator
card σ · ⌈C⌉₊ at every sufficiently fine resolution.

The archive applies P.M64368:29–37 to each block under p ≠ 2.
GridInputs.eventual carries that conclusion as a hypothesis here.
In SlotEstimates, MovesSteps pairs both bounds of P.M94311:198–200.
The final pt uses Y_eq to expose the source's definitional equality.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators RationalAbcReading.Lifts.MetricCone
open Sampling SubmoduleModel

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Sample → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem nonnegativeIndicator_insert {β : σ} {T : Finset σ} (h : β ∉ T) : nonnegativeIndicator (insert β T) = Pi.single β 1 + nonnegativeIndicator T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [nonnegativeIndicator, e, h]
  · simp [nonnegativeIndicator, e]

namespace GridInputs
variable (d : GridInputs ζ κ j E)

private theorem twist_insert (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    twistedFiltration ζ j E z (nonnegativeIndicator (insert β T)) 0 = (d.blocks.first β (z β)).up ⊞₂ twistedFiltration ζ j E z (nonnegativeIndicator T) 0 := by
  rw [← d.modelInputs.single_twist, ← d.twist_add, nonnegativeIndicator_insert h, add_zero]

include d in
private theorem twist_eq_of_agree {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    twistedFiltration ζ j E z (nonnegativeIndicator T) 0 = twistedFiltration ζ j E z' (nonnegativeIndicator T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.twist_fixed z fun _ => le_rfl).trans (d.twist_fixed z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.twist_insert z hβ, d.twist_insert z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem distinct_slots (β β' : σ) (h : β ≠ β') (w w') :
    cancelsAlong (d.blocks.first β w) (d.blocks.first β' w').up ∧ cancelsAlong (d.blocks.first β w) (d.blocks.first β' w').down := d.distinct h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, SlotApproximation d.spectral (d.blocks.first β) D c)

private def productAction (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) : (W.M.toSubmoduleModel.endomorphismAlgebra)ˣ :=
  orderedUnit d.distinct_slots (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem productAction_val (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) : (productAction u ξ).1 = orderedProduct fun β => ((u β).U (ξ β)).1 := rfl
private theorem productAction_inv (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) : (productAction u ξ)⁻¹.1 = orderedProduct fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem productAction_zero : productAction u 0 = 1 := Units.ext (by simp only [productAction_val, Pi.zero_apply, SlotApproximation.U_zero]; exact orderedProduct_one)

-- Use the one-slot expansion between each pair of floor cuts.
private theorem blockPolynomial_product {f : σ → WittVector p (PrimeFieldClosure p) → W.M.toSubmoduleModel.endomorphismAlgebra} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → W.M.toSubmoduleModel.endomorphismAlgebra}
    (hf : ∀ β ξ, SupportedOnSlot d.spectral (d.blocks.first β) (f β ξ)) (hPoly : ∀ β, SlotPolynomial W.M (d.spectral.cut (d.blocks.first β 0) p D) (f β) (co β)) :
    d.modelInputs.model.BlockPolynomial D fun ξ => orderedProduct fun β => f β (ξ β) := fun k k' => by
  have cell := d.floor_product D
  have pr : ∀ (k : σ → ℤ) β, SupportedOnSlot d.spectral (d.blocks.first β) (d.spectral.cut (d.blocks.first β 0) p D (k β)) := fun _ _ => .of_eval 0 _
  obtain ⟨x, wt, val⟩ := prod_mem_homogeneousActions (fun β => homogeneous_of_slot (j := j) (β := β) (hPoly β) (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, orderedProduct_mul d.distinct_slots (pr k') fun β => hf β _,
      orderedProduct_mul d.distinct_slots (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem product_stabilizes {S : W.M.Sub Unit} (h : ∀ β w, cancelsAt (d.blocks.first β w) S) (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) :
    Stabilizes (productAction u ξ).1 S := prod_stabilizes (fun β => (u β).stabilizes _ (h β)) _

private theorem product_commutes_sum (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (productAction u ξ).1 (d.modelInputs.model.e (pairSum ⁻¹' F)) :=
  d.modelInputs.model.commute_cell_of_stable (measurable_pairSum hF) (product_stabilizes u (fun β w => d.cancels_sum β w hF) ξ)
    (product_stabilizes u (fun β w => d.cancels_sum β w hF.compl) ξ)

private theorem product_preserves_vertical (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) (β : σ) (a : ℝ) :
    (d.modelInputs.model.C.cell {ω | a ≤ (ω β).2}).mapEnd (productAction u ξ).1 = d.modelInputs.model.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.second_cell, ← d.second_twist 0]
  -- P.M87874:72 upgrades inclusion to equality by conservation of length.
  exact ValuedSpace.eq_of_le_of_length_ge
    (product_stabilizes u (fun β' w => d.cancels_off β' w 0 rfl a) ξ)
    (length_mapEnd_unit (M := W.M) (productAction u ξ) _).ge

variable (hc : 0 ≤ c)
include hc

-- Only the β-factor needs its defect allowance. Every other factor preserves this step.
private theorem product_defect (ξ ε : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) (β : σ) :
    MapsSteps ((productAction u ε)⁻¹ * (productAction u ξ)⁻¹ * productAction u (ξ + ε)).1 (d.blocks.first β 0).up (d.blocks.first β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WittCoordinates.CoordinateFamily p σ (PrimeFieldClosure p)) β, SupportedOnSlot d.spectral (d.blocks.first β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).inv
  rw [Units.val_mul, Units.val_mul, productAction_inv, productAction_inv, productAction_val, orderedProduct_mul d.distinct_slots (inv ε) (inv ξ),
    orderedProduct_mul d.distinct_slots (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prod_mapsSteps (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact ((u β').defect (ξ β') (ε β')).1
  · have hOther := fun a w => (d.distinct h w 0).1 a
    refine (MapsSteps.of_stable fun a => ?_).mono (by positivity)
    exact (((u β').inv_stabilizes _ (hOther a)).mul ((u β').inv_stabilizes _ (hOther a))).mul ((u β').stabilizes _ (hOther a))

-- Split off β when it belongs to T. The remaining summand has zero error.
private theorem twist_one_slot {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : MapsSteps ((u β).U (z' β)).1 (twistedFiltration ζ j E z (nonnegativeIndicator T) 0) (twistedFiltration ζ j E z' (nonnegativeIndicator T) 0) (c / (p : ℝ) ^ D) := by
  have offSlot : ∀ T : Finset σ, β ∉ T → MapsSteps ((u β).U (z' β)).1 (twistedFiltration ζ j E z (nonnegativeIndicator T) 0) (twistedFiltration ζ j E z' (nonnegativeIndicator T) 0) 0 :=
    fun T hT => by
    rw [d.twist_eq_of_agree (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .of_stable fun a => (u β).stabilizes _ fun w => d.cancels_off β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.twist_insert z (T.notMem_erase β), d.twist_insert z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using ((u β).pt (z' β)).1.box (offSlot _ (T.notMem_erase β))
  · exact (offSlot T hβ).mono (by positivity)

-- A slot is used at most once, so each new twist starts at zero there.
private theorem twist_list (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    MapsSteps (l.map fun β => ((u β).U (z β)).1).prod (twistedFiltration ζ j E 0 (nonnegativeIndicator T) 0)
      (twistedFiltration ζ j E (fun β => if β ∈ l then z β else 0) (nonnegativeIndicator T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using MapsSteps.of_stable fun a => Stabilizes.one ((twistedFiltration ζ j E 0 (nonnegativeIndicator T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := twist_one_slot u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem twist_all (z : σ → ℤ) (T : Finset σ) : MapsSteps (productAction u (WittCoordinates.integerWittPoint p (PrimeFieldClosure p) z)).1 (twistedFiltration ζ j E 0 (nonnegativeIndicator T) 0)
    (twistedFiltration ζ j E z (nonnegativeIndicator T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := twist_list u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end GridInputs

theorem GridInputs.eventual_approximation (d : GridInputs ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (Approximation d.modelInputs.model D c) := by
  choose c hc using fun β => d.eventual hp β
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, SlotApproximation d.spectral (d.blocks.first β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := productAction u
            zero := productAction_zero u
            poly := blockPolynomial_product (fun β => (u β).over) fun β => (u β).poly
            inverse_poly := blockPolynomial_product (fun β ξ => ((u β).over ξ).inv) fun β => (u β).inverse_poly
            commutes_sum := fun ξ _ => product_commutes_sum u ξ
            preserves_vertical_cut := product_preserves_vertical u
            defect_bound := fun ξ ε β a => ?_
            pt := fun z T a => by
              rw [d.modelInputs.Y_eq, d.modelInputs.Y_eq, const]
              exact twist_all u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.first_cell β a)).trans_le
    ((product_defect u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.first_cell β _).symm)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
