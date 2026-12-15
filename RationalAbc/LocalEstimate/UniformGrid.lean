import RationalAbc.LocalEstimate.GridBlocks

/-!
# One tolerance for all finite grids

Project 11, P.M75652. Reading of Alpöge–Anonymous–Claude.
Enlarge the side s β of a box of monomials by c · p^(j β). Choose the
sides so that the ratio of the enlarged count to the original count is
at most 1 + η. The maximum enlarged side is the uniform tolerance. This
choice is made before either the space or the cell grid is supplied.

The zero multi-index lies even in a box with a zero side, so we may
rescale length by the reciprocal of the original count. The smaller
box embeds in the coefficient model, giving the lower length bound.
The larger box bounds its entire support, giving the upper bound.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open scoped NNReal
namespace PrimeGeometry.Estimates
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_degreeBox (j s : B → ℕ) : Fintype.card (DegreeBox p j s) =
    {I : Coordinates.WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, Coordinates.WittCoordinates.slotDegree p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_degreeBox_pos (j s : B → ℕ) : 0 < Fintype.card (DegreeBox p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [Coordinates.WittCoordinates.slotDegree]⟩⟩

private theorem project_preserves_stable {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type}
    (G : GridProjections M ι) {S : M.Sub Unit} (hS : G.IsGridStable S) (H : Set ι) : S.mapEnd (G.projectGrid H) ≤ S := by
  classical
  unfold GridProjections.projectGrid Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g S).trans (sup_le hf hg))
    ((Sub.mapEnd_zero S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero S).trans_le bot_le

theorem uniformFiniteGridLift : UniformLiftInput := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, growth⟩ := RationalAbcReading.LocalEstimate.exists_box_with_small_growth p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  change ({I : Coordinates.WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, Coordinates.WittCoordinates.slotDegree p I β ≤ s β + c * p ^ j β}.ncard : ℝ) ≤
    (1 + η) * {I : Coordinates.WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, Coordinates.WittCoordinates.slotDegree p I β ≤ s β}.ncard at growth
  rw [← card_degreeBox j s, ← card_degreeBox j fun β => s β + c * p ^ j β] at growth
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (DegreeBox p j s) := Nat.cast_pos.2 (card_degreeBox_pos j s)
  obtain ⟨C⟩ := exists_coefficientModel w s
  obtain ⟨Z⟩ : Nonempty (GridRealization.ScaledSubspace C.𝕄 (Fintype.card (DegreeBox p j s) : ℝ)⁻¹) :=
    GridRealization.exists_scaledSubspace C.𝕄 (Fintype.card (DegreeBox p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_degreeBox_pos j s).ne'))
  obtain ⟨a, ha⟩ := GridRealization.exists_gradedAction C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.lift_inf S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.lift_inf
            lift_top := Z.lift_top
            length := fun S => ⟨?_, ?_⟩
            respects_grid := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : DegreeBox p j s → DegreeBox p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.length_lift_lower (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ subspaceLength S := ENNReal.toReal_nonneg
    refine (Z.length_lift_upper (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 growth) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.rep_projection, GridRealization.projection_apply_fiber]
    exact project_preserves_stable w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.le_lift bound d).trans
      (mono (w.G.gridSpace_mono fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.lift_le bound H).trans (a.G.gridSpace_mono fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.gc_mapEnd_comapEnd _).monotone_l (w.G.gridSpace_mono fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
