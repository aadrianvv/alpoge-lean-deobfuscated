import RationalAbc.LocalEstimate.SlotTransport

/-!
# Eventual one-slot approximation in an ambient space

Project 11, P.M64368, conditional replay. The archive proves its
inputs elsewhere. Here compat assumes spectral naturality from
P.M39365:259 and expand assumes the conclusion of P.M71116:120.
Under compat the transport of the digit product is proved. MovesSteps
absorbs the unit action rewrite via P.M94311:198–200. We transport
both errors and take the larger constant for a common tolerance.

The archived block P.M30832:62–84 has scale κ in its pairing laws.
BlockMotion permits any line with common down part (P.M61352:26)
and the two bounds proved at P.M90351:146,168. These become inputs.
The scale disappears because those conclusions use no explicit κ.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SlotTransport
open ValuedSpace

variable {p m : ℕ} [Fact p.Prime] {Ω M : ValuedSpace.{0} (PrimeFieldClosure p)}
  {C : SlotCalculus Ω} {C' : SlotCalculus M}
  (T : CharacterLaws C) (T' : CharacterLaws C')

-- P.M71116:120–124 with the spectral cuts made explicit.
def HasSlotExpansions (T' : CharacterLaws C') : Prop :=
  ∀ {n : ℕ} (L : ZMod (p ^ n) → OppositePair M) (D : ℕ), (∀ z, (L z).down = (L 0).down) →
  ∃ co invCoeffs : (Fin n →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra,
    SlotPolynomial M (C'.cut (L 0) p D) (fun ξ => (T'.slotAction L D ξ).1) co ∧
    SlotPolynomial M (C'.cut (L 0) p D) (fun ξ => (T'.slotAction L D ξ)⁻¹.1) invCoeffs ∧
    (∀ φ, (∀ z, C'.commutesWith (L z) φ) → (∀ ξ, Commute φ (T'.slotAction L D ξ).1) ∧
      ∀ I, Commute φ (co I) ∧ Commute φ (invCoeffs I)) ∧
    ∀ S, (∀ z, cancelsAt (L z) S) →
      (∀ ξ, Stabilizes (T'.slotAction L D ξ).1 S ∧ Stabilizes (T'.slotAction L D ξ)⁻¹.1 S) ∧
      ∀ I, Stabilizes (co I) S ∧ Stabilizes (invCoeffs I) S

/-- Data used from a single block. The two eventual bounds are
P.M90351:146–148,168 with P.M94311:75–76,198–200 expanded. -/
structure BlockMotion (T : CharacterLaws C) (m : ℕ) where
  line : ZMod (p ^ (m + 1)) → OppositePair Ω
  same_down : ∀ z, (line z).down = (line 0).down
  defect : p ≠ 2 → ∃ c : ℝ, ∀ᶠ D in atTop,
    ∀ q : WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p),
      MovesSteps ((T.slotAction line D q.2)⁻¹ * (T.slotAction line D q.1)⁻¹ *
        T.slotAction line D (q.1 + q.2)) (line 0).up (line 0).up (c / (p : ℝ) ^ D)
  point : p ≠ 2 → ∃ c : ℝ, ∀ᶠ D in atTop, ∀ z : ℤ,
    MovesSteps (T.slotAction line D z) (line 0).up (line z).up (c / (p : ℝ) ^ D)

private theorem approximation_of_bounds {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → OppositePair Ω) (hL : ∀ z, (L z).down = (L 0).down)
    {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : PreservesLength Φ)
    (compat : Compatible C C' h) (expand : HasSlotExpansions T')
    (defect : ∀ ξ ε, MovesSteps ((T.slotAction L D ε)⁻¹ * (T.slotAction L D ξ)⁻¹ * T.slotAction L D (ξ + ε)) (L 0).up (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, MovesSteps (T.slotAction L D z) (L 0).up (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (SlotApproximation C' (fun z => pair h (L z)) D c) := by
  obtain ⟨co, invCoeffs, g, g', commutes, stable⟩ := expand (fun z => pair h (L z)) D fun z => congrArg (mapUnitFiltration Φ (h Unit)) (hL z)
  refine ⟨⟨T'.slotAction _ D, T'.slot_zero _ D, co, invCoeffs, g, g', commutes, stable, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (moves_steps h).2 (defect ξ ε)
    have inv : ∀ η, Units.map (operators Φ).toMonoidHom (T.slotAction L D η)⁻¹ = (T'.slotAction (fun z => pair h (L z)) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (slot_map T T' compat L D η))
    rwa [(Units.map _).map_mul, (Units.map _).map_mul, inv, inv, slot_map T T' compat L D] at this
  · have := (moves_steps h).2 (pt z)
    rwa [slot_map T T' compat L D] at this

theorem eventual_slot (hp : p ≠ 2) (X : BlockMotion T m) {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : PreservesLength Φ)
    (compat : Compatible C C' h) (expand : HasSlotExpansions T') :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (SlotApproximation (n := m + 1) C' (fun z => pair h (X.line z)) D c) := by
  obtain ⟨c₁, defect⟩ := X.defect hp
  obtain ⟨c₂, pt⟩ := X.point hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [defect, pt] with D defect pt
  refine approximation_of_bounds T T' X.line X.same_down h compat expand (fun ξ ε => ?_) fun z => ?_
  · exact (defect (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.SlotTransport
