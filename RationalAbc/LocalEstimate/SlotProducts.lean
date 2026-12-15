import RationalAbc.LocalEstimate.SlotEstimates

/-!
# Ordered products of operators supported on different slots

Project 11, P.M25686. SupportedOnSlot means that the operator commutes
with every endomorphism commuting with the whole spectral family of
the slot. Operators on distinct slots commute once the opposite pairs
satisfy the cancellation conditions below. This uses the supplied
spectral commutation law of P.M39365:287.

The factors inside a slot need not commute. We only move a factor
past factors from different slots. In particular we may multiply the
inverses in the same order as the original factors.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

variable {C : SlotCalculus M}

section SupportedOnSlot
variable {Z Z' : Type} {L : Z → OppositePair M} {L' : Z' → OppositePair M} {φ φ' : M.toSubmoduleModel.endomorphismAlgebra}

def SupportedOnSlot (C : SlotCalculus M) (L : Z → OppositePair M) (φ : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ ψ, (∀ z, C.commutesWith (L z) ψ) → Commute ψ φ

theorem SupportedOnSlot.of_eval (z : Z) (f : ℝ → K) : SupportedOnSlot C L (C.eval (L z) f) := fun _ h => (h z f).symm
theorem SupportedOnSlot.mul (h : SupportedOnSlot C L φ) (h' : SupportedOnSlot C L φ') : SupportedOnSlot C L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem SupportedOnSlot.inv {u : (M.toSubmoduleModel.endomorphismAlgebra)ˣ} (h : SupportedOnSlot C L u.1) : SupportedOnSlot C L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem SupportedOnSlot.commute (keep : ∀ z z', cancelsAlong (L z) (L' z').up ∧ cancelsAlong (L z) (L' z').down) (h : SupportedOnSlot C L φ)
    (h' : SupportedOnSlot C L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => C.commute (keep z z').1 (keep z z').2 f
end SupportedOnSlot

section SingleSlot
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → OppositePair M} {c c' : ℝ}

theorem SlotApproximation.over (u : SlotApproximation C L D c) (ξ : WittVector p K) : SupportedOnSlot C L (u.U ξ).1 :=
  fun ψ h => (u.commutes ψ h).1 ξ

theorem SlotApproximation.stabilizes (u : SlotApproximation C L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, cancelsAt (L z) T) : Stabilizes (u.U ξ).1 T := ((u.stable T h).1 ξ).1

theorem SlotApproximation.inv_stabilizes (u : SlotApproximation C L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, cancelsAt (L z) T) : Stabilizes (u.U ξ)⁻¹.1 T := ((u.stable T h).1 ξ).2

def SlotApproximation.mono (u : SlotApproximation C L D c) (h : c ≤ c') : SlotApproximation C L D c' :=
  { u with
    defect := fun ξ ε => (u.defect ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end SingleSlot

-- Both the range of the projector and the range of its complement are invariant.
theorem commute_of_stable_images {φ e : M.toSubmoduleModel.endomorphismAlgebra} (he : e * e = e) (h : Stabilizes φ (operatorImage e)) (h' : Stabilizes φ (operatorImage (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (Sub.mapEnd_top_le_iff_left_mul he).1 ((Sub.mapEnd_mul φ e (⊤ : M.Sub Unit)).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (Sub.mapEnd_top_le_iff_left_mul (IsIdempotentElem.one_sub he)).1 ((Sub.mapEnd_mul φ _ (⊤ : M.Sub Unit)).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

-- A repeated index could force a swap inside one slot. Nodup excludes this.
theorem prod_pairwise_mul {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have hCommute : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), hCommute.eq, mul_assoc, mul_assoc]

theorem prod_stabilizes {f : σ → M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ β, Stabilizes (f β) S) (l : List σ) :
    Stabilizes (l.map f).prod S := by
  induction l with
  | nil => exact .one S
  | cons β l ih => exact (h β).mul ih

theorem prod_mapsSteps {f : σ → M.toSubmoduleModel.endomorphismAlgebra} {x : M.UnitFiltration} {c : ℝ} (h : ∀ β, MapsSteps (f β) x x c) (l : List σ) :
    MapsSteps (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using MapsSteps.of_stable fun a => Stabilizes.one (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

-- Fix a common order once for all products over the index type.
def orderedProduct {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem orderedProduct_one {A : Type} [Monoid A] : orderedProduct (fun _ : σ => (1 : A)) = 1 := by simp [orderedProduct]

variable {Z : σ → Type} {L : ∀ β, Z β → OppositePair M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', cancelsAlong (L β z) (L β' z').up ∧ cancelsAlong (L β z) (L β' z').down)
include keep

theorem orderedProduct_mul {f g : σ → M.toSubmoduleModel.endomorphismAlgebra} (hf : ∀ β, SupportedOnSlot C (L β) (f β)) (hg : ∀ β, SupportedOnSlot C (L β) (g β)) :
    orderedProduct f * orderedProduct g = orderedProduct fun β => f β * g β :=
  (prod_pairwise_mul (fun β β' h => (hg β).commute (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def orderedUnit (u : σ → (M.toSubmoduleModel.endomorphismAlgebra)ˣ) (hu : ∀ β, SupportedOnSlot C (L β) (u β).1) : (M.toSubmoduleModel.endomorphismAlgebra)ˣ where
  val := orderedProduct fun β => (u β).1
  inv := orderedProduct fun β => (u β)⁻¹.1
  val_inv := by simp only [orderedProduct_mul keep hu fun β => (hu β).inv, Units.mul_inv, orderedProduct_one]
  inv_val := by simp only [orderedProduct_mul keep (fun β => (hu β).inv) hu, Units.inv_mul, orderedProduct_one]
end Prod

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
