import RationalAbc.LocalEstimate.CharacterReversal

/-!
# Transporting the existing coefficient algebra

Project 11, P.M44118:37–39 and P.M62172:62–89. Reading of
Alpöge–Anonymous–Claude. Although E need not be commutative, the
coefficients of an operator representation commute. Apply the elimination
results in their commutative subalgebra and keep the injective map into E.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- P.M44118:37–39
variable {S S' : Type} [CommRing S] [CommRing S']

omit [Fintype ι] [DecidableEq ι] in
theorem CoordinateFamily.map_integerWittPoint (f : S →+* S') (z : ι → ℤ) : CoordinateFamily.map f (integerWittPoint p S z) = integerWittPoint p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

-- P.M62172:62–67,69–89
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

theorem OperatorRepresentation.mul_mem_operatorDegreeSpan (h : OperatorRepresentation p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ operatorDegreeSpan p K t S) (hy : y ∈ operatorDegreeSpan p K t S') : x * y ∈ operatorDegreeSpan p K t S'' := by
  have h' := (operatorRepresentation_iff_elimination (p := p) (K := K) t).mp h
  exact h'.mul_mem_operatorDegreeSpan hS hx hy

theorem OperatorRepresentation.exists_multiplicative_polynomial (h : OperatorRepresentation p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : CoordPolynomial A dep), Function.Injective f ∧ MultiplicativePolynomial p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : CoordinateFamily p ι K, f (ev A dep (CoordinateFamily.map (algebraMap K A) y) T) = operatorValue t y := by
  have h' := (operatorRepresentation_iff_elimination (p := p) (K := K) t).mp h
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hEval⟩ := h'.exists_multiplicative_polynomial
  exact ⟨A, inferInstance, inferInstance, f, T, hf,
    (multiplicative_iff_elimination (p := p) (dep := dep) (T := T)).mpr hT, hcoeff, hEval⟩

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
