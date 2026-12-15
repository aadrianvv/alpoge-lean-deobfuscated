import RationalAbc.LocalEstimate.WittLiftData
import RationalAbc.LocalEstimate.Annihilators
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Elimination.WeightedSimplexCount

/-!
# Weight and translation facts in the local coordinates

Project 11, selected inputs from P.M28137 and P.M44118.
Reading of Alpöge–Anonymous–Claude. Regroup the weight by slots and
transport the existing finite-dimensionality and translation results.
In particular, nonnegative slot weights ensure that translation
preserves the strict cutoff used to form the truncated space.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- P.M28137:46–100
theorem coordWeight_pos (v : Coordinate dep) : 0 < coordWeight p v := by
  exact RationalAbcReading.Certificates.coordWeight_pos (p := p) (dep := dep) v

theorem coordWeight_le_one (v : Coordinate dep) : coordWeight p v ≤ 1 := by
  rw [coordWeight, div_le_one (pow_pos (show (0 : ℝ) < p from Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
theorem indexWeight_add (ω : ι → ℝ) (a b : WittMultiIndex dep) : indexWeight p ω (a + b) = indexWeight p ω a + indexWeight p ω b := map_add _ _ _
theorem indexWeight_nonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : WittMultiIndex dep) : 0 ≤ indexWeight p ω a := by
  exact RationalAbcReading.Certificates.indexWeight_nonneg (p := p) (dep := dep) h a

theorem indexWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ l, ω l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
  exact RationalAbcReading.Auxiliary.indexWeight_eq_sum (p := p) (dep := dep) ω a

theorem finite_bounded_indices [Finite ι] (γ : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a ≤ γ}.Finite := by
  exact RationalAbcReading.LocalEstimate.finite_bounded_indices (p := p) (dep := dep) γ

variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : CoordPolynomial K dep}

theorem mem_weightBelow_iff : Q ∈ weightBelow p dep K ω γ ↔ ∀ a ∈ Q.support, indexWeight p ω a < γ := Iff.rfl
theorem mem_weightAtLeast_iff : Q ∈ weightAtLeast p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ indexWeight p ω a := Iff.rfl

theorem support_product {a : WittMultiIndex dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩

-- P.M28137:189–192 and 354–363
section
variable [Fintype ι] [DecidableEq ι]

theorem translate_mem_weightBelow (hω : ∀ l, 0 ≤ ω l) (y : CoordinateFamily p ι K) (h : Q ∈ weightBelow p dep K ω γ) : translateWitt dep K y Q ∈ weightBelow p dep K ω γ := by
  exact RationalAbcReading.LocalEstimate.translate_mem_weightBelow (p := p) (dep := dep) (K := K) (Q := Q) hω y h
end

section
variable {k : Type} [Field k] [Finite ι]

instance (N : ℝ) : Module.Finite k (truncatedSpace p dep k N) :=
  RationalAbcReading.LocalEstimate.finite_truncatedSpace (p := p) (dep := dep) (K := k) N

end

-- P.M44118:249–257
theorem translate_zero : translateWitt dep K (0 : CoordinateFamily p ι K) = AlgHom.id K _ := by
  exact RationalAbcReading.LocalEstimate.translate_zero (p := p) (dep := dep) (K := K)

theorem translate_add (y y' : CoordinateFamily p ι K) (Q : CoordPolynomial K dep) : translateWitt dep K (y + y') Q = translateWitt dep K y (translateWitt dep K y' Q) := by
  exact RationalAbcReading.LocalEstimate.translate_add (p := p) (dep := dep) (K := K) y y' Q

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
