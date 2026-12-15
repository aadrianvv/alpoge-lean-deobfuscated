import RationalAbc.LocalEstimate.GaussianData
import RationalAbc.LocalEstimate.FiltrationIdentities

/-!
# Reading the two coordinate filtrations in the ambient valued space

This adapter keeps the source block vectors, cyclic level spans and
length-preserving map into W.M. The two image laws of P.M30832:100–104
are assumptions. Applying them at y = 0 and at the required level shows
that each coordinate is a selector. At level zero the cyclic span itself
is zero, so no nonexistent digit is selected.

The final construction checks how P.M16955's two block identities imply
the smaller shift hypotheses used in ThresholdConstruction. The arguments
start with the blocks and the Gaussian model, including its single-twist
identity. They do not construct these inputs from sampling.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
open scoped NNReal BigOperators
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates

-- Project 11 · P.M39365 · lines 219–222
structure OppositePair {K : Type} [Field K] (M : ValuedSpace.{0} K) where
  up : M.UnitFiltration
  down : M.UnitFiltration
  opposite : LatticeFiltration.IsOpposite up down

namespace GaussianGrid
open Sampling Selectors ValuedSpace

-- P.M60767:17,20 and P.M30832:16,26
abbrev BlockVector (p m : ℕ) := ℕ →₀ ZMod (p ^ (m + 1))
abbrev basisVector {p m : ℕ} (l : ℕ) : BlockVector p m := Finsupp.single l 1
abbrev BlockSubmodule (p m : ℕ) := Submodule (ZMod (p ^ (m + 1))) (BlockVector p m)

def levelSpan {p m : ℕ} (v : BlockVector p m) (i : ℕ) : BlockSubmodule p m :=
  Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • v}

-- P.M07926:18
def residueAt (p j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))

-- P.M00706:152
private theorem levelSpan_zero {p m : ℕ} (v : BlockVector p m) : levelSpan v 0 = ⊥ := by
  rw [levelSpan, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
    Submodule.span_zero_singleton]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)}

/-- The used projections of P.M30832:62–65,81–84,93–104 and P.M73559:30–34,55–56.
The last two clauses expose the positive halves of the mapped opposite pairs.
The first comes from the span in P.M61352:18–24 and the second is definitional. -/
structure BlockImages (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ)
    (j : σ → ℕ) (E : σ × Bool → Sample → ZMod (p ^ n)) where
  lt : ∀ β, j β < n
  uniform : UniformSample fun ω α => E α ω
  linear : ResidueGeometry.LinearLaws ζ κ
  Ω : σ → ValuedSpace.{0} (PrimeFieldClosure p)
  assign : ∀ β, BlockSubmodule p (j β) → (Ω β).UnitFiltration
  bot : ∀ β, assign β ⊥ = 0
  φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel
  length : ∀ β, PreservesLength (φ β)
  first_image : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    mapUnitFiltration (φ β) (length β Unit)
      (assign β (levelSpan (basisVector 0 + residueAt p (j β + 1) y • basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  second_image : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    mapUnitFiltration (φ β) (length β Unit) (assign β (levelSpan (basisVector 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)
  first : ∀ β, ZMod (p ^ (j β + 1)) → OppositePair W.M
  second : σ → OppositePair W.M
  first_span : ∀ β z, (first β z).up = mapUnitFiltration (φ β) (length β Unit)
    (assign β (Submodule.span _ {basisVector 0 + z • basisVector 1}))
  second_span : ∀ β, (second β).up = mapUnitFiltration (φ β) (length β Unit)
    (assign β (levelSpan (basisVector 1) (j β + 1)))

namespace BlockImages
variable (d : BlockImages ζ κ j E)

-- P.M94311:146 and P.M75375:21–24
abbrev intoAmbient (β : σ) : (d.Ω β).UnitFiltration → W.M.UnitFiltration :=
  mapUnitFiltration (d.φ β) (d.length β Unit)

theorem intoAmbient_zero (β : σ) : d.intoAmbient β 0 = 0 :=
  LatticeFiltration.mapPreserving_zero _ _ _

theorem intoAmbient_box (β : σ) (x y : (d.Ω β).UnitFiltration) :
    d.intoAmbient β (x ⊞₂ y) = d.intoAmbient β x ⊞₂ d.intoAmbient β y :=
  LatticeFiltration.mapPreserving_box _ _ _ (d.φ β).app_inf x y

-- P.M86419:23–30
theorem first_level_image (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    d.intoAmbient β (d.assign β (levelSpan (basisVector 0) i)) =
      ζ E (levelSelector n (β, false) i) := by
  rcases i with _ | i
  · rw [levelSpan_zero, d.bot, levelSelector_zero, apply_zero d.linear d.uniform,
      d.intoAmbient_zero]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [apply_levelSelector_succ d.linear d.uniform _ ⟨i, lt⟩, residueAt] using
      d.first_image β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

-- P.M86419:32–36
theorem second_level_image (β : σ) {i : ℕ} (hi : i ≤ j β) :
    d.intoAmbient β (d.assign β (levelSpan (basisVector 1) (i + 1))) =
      ζ E (levelSelector n (β, true) (i + 1)) :=
  (d.second_image β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (apply_levelSelector_succ d.linear d.uniform (β, true) ⟨i, _⟩).symm

-- P.M86419:38–40
theorem translated_first (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.first β z).up =
      d.intoAmbient β (d.assign β (levelSpan (basisVector 0 + z • basisVector 1) (j β + 1))) := by
  rw [d.first_span]
  simp [levelSpan, intoAmbient]

-- P.M86419:42–44
theorem first_at_zero (β : σ) :
    (d.first β 0).up = d.intoAmbient β (d.assign β (levelSpan (basisVector 0) (j β + 1))) := by
  rw [d.translated_first, _root_.zero_smul, add_zero]

-- P.M86419:46–48
def coordinateFiltration : σ × Bool → OppositePair W.M
  | (β, false) => d.first β 0
  | (β, true) => d.second β

-- P.M86419:50–52
theorem coordinate_up : ∀ q, (d.coordinateFiltration q).up = ζ E (levelSelector n q (j q.1 + 1))
  | (β, false) => (d.first_at_zero β).trans (d.first_level_image β le_rfl)
  | (β, true) => (d.second_span β).trans (d.second_level_image β le_rfl)

-- P.M16955:104
def blockShift (β : σ) : W.M.UnitFiltration :=
  d.intoAmbient β (d.assign β (levelSpan (basisVector 0) (j β)) ⊞₂
    d.assign β (levelSpan (basisVector 1) 1))

theorem blockShift_eq (β : σ) : d.blockShift β = shiftFiltration ζ j E β := by
  change d.intoAmbient β (d.assign β (levelSpan (basisVector 0) (j β)) ⊞₂
    d.assign β (levelSpan (basisVector 1) 1)) = _
  rw [intoAmbient_box, first_level_image d β (j β).le_succ,
    second_level_image d β (Nat.zero_le _)]
  rfl

/-- The remaining model data in P.M73559:162, P.M16955:104–107,121,215–223.
The sum identity at the twisted residue uses the integer point p ^ j β. -/
structure ModelInputs where
  pos : 0 < κ
  normal : ∀ a, CenteredGaussian (ζ E a)
  model : GaussianModel p W.M j κ
  Y_eq : ∀ z s t c, model.Y z s t c = (twistedFiltration ζ j E z s t).step c
  single_twist : ∀ (z : σ → ℤ) β,
    twistedFiltration ζ j E z (Pi.single β 1) 0 = (d.first β (z β)).up
  sum : ∀ β, (d.first β 0).up ⊞₂ (d.first β (p ^ j β)).up = d.blockShift β ⊞₂ (d.first β 0).up
  split : ∀ β a, model.C.RespectsCells ((d.blockShift β).step a)

/-- The exact two shift hypotheses in the smaller threshold interface
follow from the block expressions and their image formulas. -/
def toGaussianData (a : d.ModelInputs) : GaussianData ζ κ j E where
  pos := a.pos
  lt := d.lt
  uniform := d.uniform
  linear := d.linear
  normal := a.normal
  gaussianModel := a.model
  Y_eq := a.Y_eq
  shift_sum β := by
    have first : (d.first β 0).up = ζ E (levelSelector n (β, false) (j β + 1)) :=
      d.coordinate_up (β, false)
    rw [a.single_twist, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← first,
      ← d.blockShift_eq, a.sum]
  shift_respects β t := by rw [← d.blockShift_eq]; exact a.split β t

end BlockImages
end GaussianGrid
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates
