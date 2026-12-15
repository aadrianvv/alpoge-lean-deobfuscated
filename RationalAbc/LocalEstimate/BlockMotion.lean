import RationalAbc.LocalEstimate.SlotMotion

/-!
# Supplying the eventual approximation field of GridInputs

The block estimate must hold on each original block. Its opposite
pairs must map to the ones in the sampled model, and spectral
evaluation must commute with that map. The ambient slot expansion
is used for every slot. The result has the exact type of the
eventual field before assembling a product over all slots.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling SlotTransport

theorem BlockImages.eventual_of_motion {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → Sample → ZMod (p ^ n)}
    (b : BlockImages ζ κ j E) {C : SlotCalculus W.M}
    (T : CharacterLaws C) (expand : HasSlotExpansions T)
    (given : ∀ β, ∃ (A : SlotCalculus (b.Ω β)) (S : CharacterLaws A) (X : BlockMotion S (j β)),
      Compatible A C (b.length β) ∧ (fun z => pair (b.length β) (X.line z)) = b.first β) :
    p ≠ 2 → ∀ β, ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (SlotApproximation C (b.first β) D c) := by
  intro hp β
  obtain ⟨A, S, X, e, h⟩ := given β
  rw [← h]
  exact eventual_slot S T hp X (b.length β) e expand

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
