import RationalAbc.LocalEstimate.GridBlocks
import RationalAbc.LocalEstimate.GaussianGridLifts

/-!
# A forward lift with uniformly bounded length distortion

P.M21864. The tolerance η is strictly positive. Choose bounds s such
that enlarging each slot by c p^j increases the number of multi-indices
by a factor of at most 1 + η. The smaller box contains the zero index.
Rescale the coefficient space by the reciprocal of its smaller box size.

This normalization makes the lower length bound exactly the original
length. The upper bound uses the larger box and so costs at most the
chosen factor. The supremum of the enlarged bounds gives one natural
number that works for every grid with the specified prime, slot levels
and defect parameter. The movement estimate still uses the defect c.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M21864
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_degreeBox (j s : B → ℕ) :
    Fintype.card (DegreeBox p j s) = {I : WittCoordinates.WittMultiIndex (slotDepth j) | ∀ β, WittCoordinates.slotDegree p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_degreeBox_pos (j s : B → ℕ) : 0 < Fintype.card (DegreeBox p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittCoordinates.slotDegree]⟩⟩

theorem exists_forwardGridLift (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (w : CellGrid M j c), Nonempty (ForwardGridLift w s η) := by
  obtain ⟨s, hGrowth⟩ := RationalAbcReading.LocalEstimate.exists_box_with_small_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη

  change ({I : WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, WittCoordinates.slotDegree p I β ≤ s β + c * p ^ j β}.ncard : ℝ) ≤
    (1 + η) * {I : WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, WittCoordinates.slotDegree p I β ≤ s β}.ncard at hGrowth
  rw [← card_degreeBox j s, ← card_degreeBox j fun β => s β + c * p ^ j β] at hGrowth
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (DegreeBox p j s) := Nat.cast_pos.2 (card_degreeBox_pos j s)
  obtain ⟨C⟩ := exists_coefficientModel w s
  obtain ⟨Z⟩ : Nonempty (GridRealization.ScaledSubspace C.𝕄 (Fintype.card (DegreeBox p j s) : ℝ)⁻¹) :=
    GridRealization.exists_scaledSubspace C.𝕄 (Fintype.card (DegreeBox p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_degreeBox_pos j s).ne'))
  obtain ⟨a, ha⟩ := GridRealization.exists_gradedAction C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.lift_inf, lift_top := Z.lift_top
            length_lower S := ?_, length_upper S := ?_, le_lift := ha.le_lift bound, lift_le := ha.lift_le bound, move := ha.move }⟩
  ·
    let incl : DegreeBox p j s → DegreeBox p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.length_lift_lower (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ subspaceLength S := ENNReal.toReal_nonneg
    refine (Z.length_lift_upper (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 hGrowth) nonneg

end LinearSystems.Coordinates.GaussianGrid

end RationalAbcReading.LocalGeometry
end
