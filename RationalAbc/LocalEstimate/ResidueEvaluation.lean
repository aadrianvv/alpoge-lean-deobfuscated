import RationalAbc.LocalEstimate.LocalScales

/-!
# Evaluating constraints on weighted residues

A digit is a slot together with a level below its depth. Each digit
has two residue labels. A point y changes the first residue to the
first plus y times the second, leaving the second fixed. Each of the
two weights acts at that digit's own level.

To evaluate a point or weight constraint, intersect its step with the
common envelope and then join with the boundary. The operation is the
same for both kinds of constraints. Only the choice of the step changes.
For an expression, first reduce all the integer coordinates modulo pⁿ
and substitute these words for its leaves. Then read each weighted
step at level βσ in the filtration supplied by the residue family.

Project 11, P.M38138. The definitions use only the valued space of
a prime model. The reduction in ResidueFamily explains this interface.
-/

namespace RationalAbcReading.LocalGeometry
open Filter Topology
open scoped NNReal
noncomputable section
namespace PrimeGeometry.ResidueEvaluation
open LinearSystems LinearSystems.ResidueGeometry
open LinearSystems.Coordinates (LatticeExpression LocalScales)

section CoordinateSteps
variable {ι : Type} (dep : ι → ℕ)

abbrev Digit : Type := Coordinates.WittCoordinates.Coordinate dep

def Digit.slot {dep : ι → ℕ} (β : Digit dep) : ι := β.1.1

def Digit.level {dep : ι → ℕ} (β : Digit dep) : ℕ := β.1.2

abbrev ResidueLabel : Type := Digit dep × Bool

def shear {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : ResidueLabel dep → M) : ResidueLabel dep → M
  | (β, false) => E (β, false) + y (Digit.slot β) • E (β, true)
  | (β, true) => E (β, true)

def digitWeights {n : ℕ} (s t : Digit dep → ℝ≥0) : ResidueLabel dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = Digit.level q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def activeDigitCount [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : Digit dep => Digit.slot β ∈ T).card

structure WeightedStep (V : Type) where
  y : V
  s : Digit dep → ℝ≥0
  t : Digit dep → ℝ≥0
  β : ℝ

variable {dep}

def WeightedStep.map {V V' : Type} (f : V → V') (x : WeightedStep dep V) : WeightedStep dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def residueStep [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : Sampling.PrimeModel p}
    {n : ℕ} (ζ : ResidueGeometry.ResidueFamily W n) (E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)) (σ : ℝ)
    (x : WeightedStep dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (shear dep x.y E) (digitWeights dep x.s x.t)).step (x.β * σ)

def mapConstraint {V V' : Type} (f : V → V') : Constraint ι V → Constraint ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace LocalScales
variable (dep) (s : LocalScales) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def diagonalStep (β : Digit dep) (α : ℝ) : WeightedStep dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def weightStep (ω : ι → ℝ≥0) (γ : ℝ) : WeightedStep dep V := ⟨0, 0, fun β => ω (Digit.slot β), γ * s.N⟩

def pointStep (z : V) (T : Finset ι) (θ : ℝ) : WeightedStep dep V :=
  ⟨z, fun β => if Digit.slot β ∈ T then 1 else 0, 0, activeDigitCount dep T * s.A - θ * s.N⟩

def digitWindow (β : Digit dep) : LatticeExpression (WeightedStep dep V) := .atom (diagonalStep dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def envelope : LatticeExpression (WeightedStep dep V) :=
  match (Finset.univ : Finset (Digit dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .meetList (digitWindow dep s β) (l.map (digitWindow dep s))

def boundaryWord : LatticeExpression (WeightedStep dep V) :=
  envelope dep s ⊓ .joinList (.atom (weightStep dep s 1 1)) ((Finset.univ : Finset (Digit dep)).toList.map fun β =>
    .atom (diagonalStep dep β (s.A + s.ε * s.N)))

def constraintWord : Constraint ι V → LatticeExpression (WeightedStep dep V)
  | .t z T θ => (envelope dep s ⊓ .atom (pointStep dep s z T θ)) ⊔ boundaryWord dep s
  | .c ω γ => (envelope dep s ⊓ .atom (weightStep dep s ω γ)) ⊔ boundaryWord dep s

end LocalScales

end CoordinateSteps

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : Sampling.PrimeModel p} {n : ℕ}

def evalWord (s : LocalScales) (ζ : ResidueGeometry.ResidueFamily W n) (E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : LatticeExpression (Constraint ι V)) : W.M.Sub Unit :=
  (x.substitute fun a => LocalScales.constraintWord dep s (mapConstraint (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (residueStep ζ E σ)

end Mod

end PrimeGeometry.ResidueEvaluation

end
end RationalAbcReading.LocalGeometry
