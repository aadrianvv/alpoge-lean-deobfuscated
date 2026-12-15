import RationalAbc.LocalEstimate.GeometryModel
import RationalAbc.Elimination.WittRepresentationConvolution

/-!
# Dual weights and operator lifts on Witt coordinates

This completes project 11, P.M62496. The local model supplies the dual
weight, its three support cutoffs, and the duality conditions. Here a
coordinate β over a slot at level j acquires its own depth j + 1. Its
contribution to the extra level statistic is j / pʲ per unit of exponent.

An operator family has finite support. Evaluation sums its coefficients
against Witt monomials, in a possibly noncommutative algebra. The
representation law sends addition of Witt points to multiplication.

The lift record imposes four conditions on the operator data. Each
generator has the indicated scaled degree. A monomial maps to the
ordered product of generator powers up to terms of the same slot
weights and strictly larger level statistic. At integer points there
is a bounded-degree correction modulo a high-weight span, and in one
coordinate there is a polynomial identity with constant term one.
These are conditions to be supplied, without an existence assertion.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M62496 · lines 12–12, 16, 27–42, 55–67
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def coordinateDepth (dep : ι → ℕ) : Coordinate dep → ℕ := fun β => β.1.2 + 1

def levelMoment (a : WittMultiIndex dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def operatorValue (t : WittMultiIndex dep →₀ E) (ε : CoordinateFamily p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure OperatorRepresentation (t : WittMultiIndex dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : CoordinateFamily p ι K, operatorValue t (ε + ε') = operatorValue t ε * operatorValue t ε'

variable [DecidableEq ι]

variable (p K) in
def operatorDegreeSpan (t : WittMultiIndex dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (slotDegree p I) ∧ x = t I}

variable (p K) in
def scaledDegreeSpan (D : ℕ) (t : WittMultiIndex (coordinateDepth dep) →₀ E) (s : WittMultiIndex dep) : Submodule K E :=
  operatorDegreeSpan p K t fun w => ∀ β, w β = p ^ D * s β

-- The order in the lead clause is significant for the product in E.
variable (p K) in
structure OperatorLift [Fintype ι] (D : ℕ) (t : WittMultiIndex (coordinateDepth dep) →₀ E) (e : (ι → ℤ) → CoordPolynomial K dep)
    (ϱ : CoordPolynomial K dep →ₐ[K] E) (ν : Coordinate dep → E) : Prop where
  generator_mem : ∀ β, ν β ∈ scaledDegreeSpan p K D t (Finsupp.single β 1)
  lead : ∀ a : WittMultiIndex dep, ∀ L : List (Coordinate dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : WittMultiIndex dep | (∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) a) ∧ levelMoment p a < levelMoment p s}, scaledDegreeSpan p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ operatorDegreeSpan p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - operatorValue t (integerWittPoint p K fun β : Coordinate dep => z β.1.1) * J ∈
      operatorDegreeSpan p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : Coordinate dep, ∃ J ∈ operatorDegreeSpan p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      operatorValue t (integerWittPoint p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end LinearSystems.Coordinates.WittCoordinates

namespace LinearSystems.Coordinates.WittCoordinates
section Elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
variable {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

/-- The elimination proofs use the same evaluation with a different binder order. -/
theorem operatorValue_eq_elimination (t : WittMultiIndex dep →₀ E) (y : CoordinateFamily p ι K) :
    operatorValue t y =
      RationalAbcReading.Elimination.operatorValue (p := p) (K := K) (dep := dep) t y := rfl

omit [Fact p.Prime] in
theorem operatorDegreeSpan_eq_elimination [DecidableEq ι]
    (t : WittMultiIndex dep →₀ E) (S : (ι → ℕ) → Prop) :
    operatorDegreeSpan p K t S =
      RationalAbcReading.Elimination.operatorDegreeSpan p K (dep := dep) t S := rfl

theorem operatorRepresentation_iff_elimination (t : WittMultiIndex dep →₀ E) :
    OperatorRepresentation p K t ↔
      RationalAbcReading.Elimination.WittOperatorRepresentation p K (dep := dep) t :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩

end Elimination

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
end
