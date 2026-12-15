import RationalAbc.LocalEstimate.SlotPolynomial
import RationalAbc.LocalEstimate.ThresholdBlocks
import RationalAbc.LocalEstimate.RelativeImages

/-!
# Stability and filtration error for one slot

Project 11. A filtration descends as the real threshold increases, so
an error c permits a shift from a to a − c. Two successive operators
add their errors. The same addition rule works when one operator acts
on both factors of a box sum.

A one-slot approximation uses the spectral calculus of an opposite
pair. We expose the evaluation map and its commutation law from
P.M39365 as data. SlotApproximation reproduces the requirements of
P.M61352:39–49 in the ambient space, including both directions of
the error estimates. Producing these data at fine resolutions is a
separate input.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel
open scoped RationalAbcReading.Lifts.MetricCone

-- P.M94311:43–53. Shift the outer infimum by c + c' and the
-- summation variable by c. The remaining threshold then shifts by c'.
theorem map_box_step_le {L : Type*} [CompleteValuedLattice L]
    {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : LatticeFiltration L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [LatticeFiltration.step_box, LatticeFiltration.step_box]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := Set.mem_Iio.mpr (lt_sub_iff_add_lt.mp (Set.mem_Iio.mp hb))
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

section Invariance
variable {K : Type} [Field K] {M : SubmoduleModel.{0} K}

def Stabilizes (φ : M.endomorphismAlgebra) (T : M.Sub Unit) : Prop := T.mapEnd φ ≤ T

theorem Stabilizes.one (T : M.Sub Unit) : Stabilizes 1 T := (Sub.mapEnd_one T).le

theorem Stabilizes.mul {φ ψ : M.endomorphismAlgebra} {T : M.Sub Unit}
    (h : Stabilizes φ T) (h' : Stabilizes ψ T) : Stabilizes (φ * ψ) T :=
  (Sub.mapEnd_mul φ ψ T).trans_le ((Sub.mapEnd_mono φ h').trans h)

theorem Stabilizes.eq_of_inverse {u : M.endomorphismAlgebraˣ} {T : M.Sub Unit}
    (h : Stabilizes u.1 T) (h' : Stabilizes u⁻¹.1 T) : T.mapEnd u.1 = T := by
  refine le_antisymm h ?_
  have bound := Sub.mapEnd_mono u.1 h'
  rwa [← Sub.mapEnd_mul, Units.mul_inv, Sub.mapEnd_one] at bound

abbrev operatorImage (φ : M.endomorphismAlgebra) : M.Sub Unit := (⊤ : M.Sub Unit).mapEnd φ
end Invariance

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- P.M94311:119,162–170,176–177
def MapsSteps (φ : M.toSubmoduleModel.endomorphismAlgebra)
    (x y : M.UnitFiltration) (c : ℝ) : Prop :=
  ∀ a, (x.step a).mapEnd φ ≤ y.step (a - c)

namespace MapsSteps
variable {φ ψ : M.toSubmoduleModel.endomorphismAlgebra}
  {x y z x' y' : M.UnitFiltration} {c c' : ℝ}

theorem mono (h : MapsSteps φ x y c) (hc : c ≤ c') : MapsSteps φ x y c' :=
  fun a => (h a).trans (y.anti (sub_le_sub_left hc a))

theorem of_stable (h : ∀ a, Stabilizes φ (x.step a)) : MapsSteps φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a

theorem mul (h : MapsSteps φ y z c) (h' : MapsSteps ψ x y c') :
    MapsSteps (φ * ψ) x z (c + c') := fun a => by
  rw [Sub.mapEnd_mul, add_comm, ← sub_sub]
  exact (Sub.mapEnd_mono φ (h' a)).trans (h _)

theorem box (h : MapsSteps φ x y c) (h' : MapsSteps φ x' y' c') :
    MapsSteps φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  map_box_step_le (L := M.Sub Unit) (f := Sub.mapEnd φ) (fun _ _ => Sub.mapEnd_mono φ)
    (ValuedSpace.mapEnd_iSup (M := M) φ) h h'
end MapsSteps

-- P.M94311:198–200 states this two-sided form of the shift bound.
def MovesSteps (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.UnitFiltration) (c : ℝ) : Prop :=
  MapsSteps u.1 x y c ∧ MapsSteps u⁻¹.1 y x c

theorem MovesSteps.mono {u : M.toSubmoduleModel.endomorphismAlgebraˣ}
    {x y : M.UnitFiltration} {c c' : ℝ} (h : MovesSteps u x y c) (hc : c ≤ c') :
    MovesSteps u x y c' := ⟨h.1.mono hc, h.2.mono hc⟩

-- P.M39365:227–228
abbrev cancelsAt (x : OppositePair M) (T : M.Sub Unit) :=
  LatticeFiltration.CancelsOnIndicator x.up x.down T
abbrev cancelsAlong (x : OppositePair M) (y : M.UnitFiltration) :=
  LatticeFiltration.CancelsOnSteps x.up x.down y

/-- Only the operations used from P.M39365:255–256,287–289,302,315. -/
structure SlotCalculus (M : ValuedSpace.{0} K) where
  eval : OppositePair M → (ℝ → K) → M.toSubmoduleModel.endomorphismAlgebra
  commute : ∀ {x y : OppositePair M}, cancelsAlong x y.up → cancelsAlong x y.down →
    ∀ f g, Commute (eval x g) (eval y f)

def SlotCalculus.cut (C : SlotCalculus M) (x : OppositePair M) (p D : ℕ) (i : ℤ) :=
  C.eval x ({a : ℝ | ⌊a * (p : ℝ) ^ D⌋ = i}.indicator 1)

def SlotCalculus.commutesWith (C : SlotCalculus M) (x : OppositePair M)
    (φ : M.toSubmoduleModel.endomorphismAlgebra) := ∀ f, Commute (C.eval x f) φ

/-- The two coefficient families describe the action and its inverse.
The integer parameter of pt is cast both into Witt vectors and into
the residue ring used to choose the new opposite pair. -/
structure SlotApproximation {p n : ℕ} [Fact p.Prime] (C : SlotCalculus M)
    (L : ZMod (p ^ n) → OppositePair M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → M.toSubmoduleModel.endomorphismAlgebraˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra
  invCoeffs : (Fin n →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra
  poly : SlotPolynomial M (C.cut (L 0) p D) (fun ξ => (U ξ).1) co
  inverse_poly : SlotPolynomial M (C.cut (L 0) p D) (fun ξ => (U ξ)⁻¹.1) invCoeffs
  commutes : ∀ φ, (∀ z, C.commutesWith (L z) φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (invCoeffs I)
  stable : ∀ T, (∀ z, cancelsAt (L z) T) →
    (∀ ξ, Stabilizes (U ξ).1 T ∧ Stabilizes (U ξ)⁻¹.1 T) ∧
      ∀ I, Stabilizes (co I) T ∧ Stabilizes (invCoeffs I) T
  defect : ∀ ξ ε, MovesSteps ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) (L 0).up (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, MovesSteps (U z) (L 0).up (L z).up (c / (p : ℝ) ^ D)

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
