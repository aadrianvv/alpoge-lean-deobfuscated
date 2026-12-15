import RationalAbc.LocalEstimate.CommutingCoefficients
import RationalAbc.LocalEstimate.DualCoefficients

/-!
# Transporting the derivative representation to the truncated space

Project 11, P.M44118 and P.M62172. Reading of Alpöge–Anonymous–Claude.
The regular representation acts by Witt translation. Its coefficient
at I acts by the I-th Witt derivative. Evaluating the derivative at zero
therefore returns the polynomial coefficient at I.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

-- P.M44118:86–89,142–143,168–169
private theorem CoordinateFamily.map_zero {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    CoordinateFamily.map f (0 : CoordinateFamily p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem ev_D (x : CoordinateFamily p ι S) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  exact RationalAbcReading.Certificates.evalWitt_derivative (p := p) (dep := dep) (K := K) x I Q

theorem constantCoeff_D (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← ev_zero (p := p), ← ev_D, CoordinateFamily.map_zero, zero_add, ev_variables]

end

-- P.M62172:91–93
section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] [Infinite K]

theorem exists_strict_representation (N : ℝ) : ∃ t : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N), OperatorRepresentation p K (E := Module.End K (truncatedSpace p dep K N)) t ∧
    (∀ I Q, (t I Q : CoordPolynomial K dep) = D p K I Q) ∧ ∀ (y : CoordinateFamily p ι K) Q, (operatorValue (p := p) (K := K) (dep := dep) (E := Module.End K (truncatedSpace p dep K N)) t y Q : CoordPolynomial K dep) = translateWitt dep K y Q := by
  obtain ⟨t, ht, hD, hEval⟩ :=
    RationalAbcReading.Elimination.exists_strict_operator_representation
      (p := p) (dep := dep) (K := K) N
  -- Both representation records have exactly the identity and addition laws.
  exact ⟨t, ⟨ht.zero, ht.add⟩, hD, hEval⟩

end

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
