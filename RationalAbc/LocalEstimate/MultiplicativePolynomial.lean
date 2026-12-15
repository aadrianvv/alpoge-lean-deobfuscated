import RationalAbc.LocalEstimate.TraceEvaluation
import RationalAbc.Elimination.WittRepresentationPrimeShift
import RationalAbc.Elimination.FirstDerivativeOriginal

/-!
# Multiplicative polynomials in the local coordinate notation

Project 11, P.M44118:18–35,340–342 and P.M62172:15–53.
Reading of Alpöge–Anonymous–Claude. Apply the existing elimination
lemmas to the same underlying coordinates. The record of two laws
transfers field by field. The submodule of coefficients with prescribed
slot degrees is definitionally the same submodule in both presentations.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

theorem ev_congr {z z' : CoordinateFamily p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  exact RationalAbcReading.Auxiliary.evalWitt_congr (K := K) (p := p) (dep := dep) h

theorem map_ev (φ : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    φ (ev K dep z Q) = ev K dep (CoordinateFamily.map (φ : S →+* S') z) Q := by
  exact RationalAbcReading.Auxiliary.map_evalWitt φ z Q

theorem CoordinateFamily.map_add (f : S →+* S') (x y : CoordinateFamily p ι S) : CoordinateFamily.map f (x + y) = CoordinateFamily.map f x + CoordinateFamily.map f y := by
  exact RationalAbcReading.Auxiliary.mapFamily_add f x y

theorem partial_zero_of_first_derivatives_zero [Finite ι] [DecidableEq ι] {l : ι} {Q : CoordPolynomial K dep}
    (h : ∀ v : Coordinate dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : Coordinate dep) (hSlot : v.1.1 = l) :
    pderiv v Q = 0 := by
  exact RationalAbcReading.Elimination.partial_zero_of_first_derivatives_zero (p := p) (K := K) (dep := dep) (Q := Q) h v hSlot

end LinearSystems.Coordinates.WittCoordinates

-- P.M62172:15–53
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure MultiplicativePolynomial {A : Type} [CommRing A] (T : CoordPolynomial A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : CoordinateFamily p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def coefficientDegreeSpan (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : CoordPolynomial A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : CoordPolynomial A dep}

theorem multiplicative_iff_elimination :
    MultiplicativePolynomial p T ↔ RationalAbcReading.Elimination.WittMultiplicativePolynomial p (dep := dep) T :=
  ⟨fun h => ⟨h.zero, h.add⟩, fun h => ⟨h.zero, h.add⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem coefficientDegreeSpan_eq_elimination (K : Type) [CommRing K] [Algebra K A] (w : ι → ℕ) :
    coefficientDegreeSpan p K T w =
      RationalAbcReading.Elimination.coefficientDegreeSpan p K (dep := dep) T w := rfl

theorem MultiplicativePolynomial.derivative_eigen (h : MultiplicativePolynomial p T) (I : WittMultiIndex dep) : D p A I T = C (T.coeff I) * T := by
  exact (multiplicative_iff_elimination.mp h).derivative_eigen I

theorem MultiplicativePolynomial.mul_mem_coefficientDegreeSpan (K : Type) [CommRing K] [Algebra K A] (h : MultiplicativePolynomial p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coefficientDegreeSpan p K T w) (hy : y ∈ coefficientDegreeSpan p K T w') : x * y ∈ coefficientDegreeSpan p K T (w + w') := by
  exact (multiplicative_iff_elimination.mp h).mul_mem_coefficientDegreeSpan K hx hy

theorem MultiplicativePolynomial.coeff_frobenius_shift (hp : (p : A) = 0) (h : MultiplicativePolynomial p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  exact (multiplicative_iff_elimination.mp h).coeff_frobenius_shift hp l i s hi

theorem MultiplicativePolynomial.coeff_top_frobenius_zero (hp : (p : A) = 0) (h : MultiplicativePolynomial p T) (v : Coordinate dep) (hSlot : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  exact (multiplicative_iff_elimination.mp h).coeff_top_frobenius_zero hp v hSlot hs

end comm
end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
