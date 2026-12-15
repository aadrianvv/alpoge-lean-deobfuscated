import RationalAbc.LocalEstimate.SlotProducts

/-!
# A one-slot action and its transport

Fix the evaluation map on opposite pairs. On the characters
a ↦ t^⌊a p^D⌋ we ask that it preserve one and multiplication.
The resulting torus action gives the two signs in P.M71116:15 and
the conjugate of their product in each nonzero Witt digit.

A map of valued spaces induces a homomorphism of operator algebras.
If the spectral evaluations agree under this map, the slot action
agrees too. Filtration shifts in both directions are then transported
by the image identity for the induced homomorphism.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace
open scoped RationalAbcReading.Lifts.MetricCone

variable {K : Type} [Field K] {Ω M : ValuedSpace.{0} K}

namespace SlotTransport
variable {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel}

def operators (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) :
    Ω.toSubmoduleModel.endomorphismAlgebra →ₐ[K] M.toSubmoduleModel.endomorphismAlgebra :=
  Φ.exists_endomorphismAlgebraHom.choose

def pair (h : PreservesLength Φ) (x : OppositePair Ω) : OppositePair M where
  up := mapUnitFiltration Φ (h Unit) x.up
  down := mapUnitFiltration Φ (h Unit) x.down
  opposite := by
    have hx := x.opposite
    unfold LatticeFiltration.IsOpposite at hx ⊢
    let F := mapUnitFiltration Φ (h Unit)
    have add : F (x.up ⊞₂ x.down) = F x.up ⊞₂ F x.down :=
      LatticeFiltration.mapPreserving_box _ _ _ Φ.app_inf x.up x.down
    have zero : F 0 = 0 := LatticeFiltration.mapPreserving_zero _ _ _
    exact add.symm.trans ((congrArg F hx).trans zero)

-- P.M94311:155–157,198–200, with the two inequalities taken separately.
theorem map_steps (h : PreservesLength Φ) {f : Ω.toSubmoduleModel.endomorphismAlgebra}
    {x y : Ω.UnitFiltration} {c : ℝ} :
    MapsSteps (operators Φ f) (mapUnitFiltration Φ (h Unit) x) (mapUnitFiltration Φ (h Unit) y) c ↔
      MapsSteps f x y c := by
  refine forall_congr' fun a => ?_
  change (Φ.app Unit (x.step a)).mapEnd (operators Φ f) ≤ Φ.app Unit (y.step (a - c)) ↔ _
  rw [show (Φ.app Unit (x.step a)).mapEnd (operators Φ f) = Φ.app Unit ((x.step a).mapEnd f) from
    (Φ.exists_endomorphismAlgebraHom.choose_spec.2.1 f Unit (x.step a)).symm]
  exact h.app_le_iff

theorem moves_steps (h : PreservesLength Φ) {u : Ω.toSubmoduleModel.endomorphismAlgebraˣ}
    {x y : Ω.UnitFiltration} {c : ℝ} :
    MovesSteps (Units.map (operators Φ).toMonoidHom u)
      (mapUnitFiltration Φ (h Unit) x) (mapUnitFiltration Φ (h Unit) y) c ↔ MovesSteps u x y c :=
  and_congr (map_steps h) (map_steps h)
end SlotTransport

-- P.M39365:302–314
def floorCharacter (p D : ℕ) (t : Kˣ) (a : ℝ) : K := (t : K) ^ ⌊a * (p : ℝ) ^ D⌋

structure CharacterLaws (C : SlotCalculus M) : Prop where
  one : ∀ x p D, C.eval x (floorCharacter p D 1) = 1
  mul : ∀ x p D s t, C.eval x (floorCharacter p D (s * t)) =
    C.eval x (floorCharacter p D s) * C.eval x (floorCharacter p D t)

namespace CharacterLaws
variable {C : SlotCalculus M} (T : CharacterLaws C)

def torus (x : OppositePair M) (p D : ℕ) : Kˣ →* M.toSubmoduleModel.endomorphismAlgebraˣ :=
  MonoidHom.toHomUnits
    { toFun := fun t => C.eval x (floorCharacter p D t)
      map_one' := T.one x p D
      map_mul' := T.mul x p D }

variable {p n : ℕ} (L : ZMod (p ^ n) → OppositePair M) (D : ℕ)

-- P.M71116:15–22. The ring inverse of 2 is used here. Oddness of p
-- enters in the estimates on this formula.
def signProduct (w : ZMod (p ^ n)) : M.toSubmoduleModel.endomorphismAlgebraˣ :=
  T.torus (L (w * 2⁻¹)) p D (-1) * T.torus (L 0) p D (-1)

open Classical in
def digitAction (w : ZMod (p ^ n)) (τ : K) : M.toSubmoduleModel.endomorphismAlgebraˣ :=
  if h : τ = 0 then 1 else
    (T.torus (L 0) p D (Units.mk0 τ h))⁻¹ * T.signProduct L D w * T.torus (L 0) p D (Units.mk0 τ h)

def slotAction (ξ : WittVector p K) : M.toSubmoduleModel.endomorphismAlgebraˣ :=
  (List.ofFn fun j : Fin n =>
    T.digitAction L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem digit_zero (w : ZMod (p ^ n)) : T.digitAction L D w 0 = 1 := dite_eq_left rfl

-- P.M71116:108–111
theorem slot_zero [Fact p.Prime] : T.slotAction L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), T.digit_zero]
end CharacterLaws

namespace SlotTransport
variable {C : SlotCalculus Ω} {C' : SlotCalculus M}
  {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel}

/-- Spectral compatibility is P.M39365:259–266. -/
def Compatible (C : SlotCalculus Ω) (C' : SlotCalculus M) (h : PreservesLength Φ) : Prop :=
  ∀ x f, operators Φ (C.eval x f) = C'.eval (pair h x) f

variable {h : PreservesLength Φ} (T : CharacterLaws C) (T' : CharacterLaws C')
  (e : Compatible C C' h)
include e

theorem torus_map (x : OppositePair Ω) (p D : ℕ) (t : Kˣ) :
    Units.map (operators Φ).toMonoidHom (T.torus x p D t) = T'.torus (pair h x) p D t :=
  Units.ext (e x (floorCharacter p D t))

variable {p n : ℕ} (L : ZMod (p ^ n) → OppositePair Ω) (D : ℕ)

-- P.M71116:24–28,116–119
theorem digit_map (w : ZMod (p ^ n)) (τ : K) :
    Units.map (operators Φ).toMonoidHom (T.digitAction L D w τ) =
      T'.digitAction (fun z => pair h (L z)) D w τ := by
  unfold CharacterLaws.digitAction CharacterLaws.signProduct
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, torus_map T T' e]

theorem slot_map (ξ : WittVector p K) :
    Units.map (operators Φ).toMonoidHom (T.slotAction L D ξ) =
      T'.slotAction (fun z => pair h (L z)) D ξ := by
  rw [CharacterLaws.slotAction, CharacterLaws.slotAction, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => digit_map T T' e L D _ _)

end SlotTransport
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
