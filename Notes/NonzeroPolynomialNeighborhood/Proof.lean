import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
Project 04, P.M04752:7–15. A neighborhood contains a product of infinite
coordinate sets. A nonzero polynomial cannot vanish on that whole product.
-/

set_option autoImplicit false

namespace NonzeroPolynomialNeighborhood

open Filter

/-- Use the product neighborhood directly: a common metric radius is not needed. -/
private theorem neighborhoodContainsInfiniteBox {ι : Type*} {c : ι → ℂ}
    {U : Set (ι → ℂ)} (neighborhood : U ∈ nhds c) :
    ∃ sides : ι → Set ℂ, (∀ i, (sides i).Infinite) ∧ Set.pi Set.univ sides ⊆ U := by
  rw [nhds_pi] at neighborhood
  obtain ⟨coordinates, _, sides, sideNeighborhoods, contained⟩ :=
    Filter.mem_pi.mp neighborhood
  refine ⟨sides, fun i => infinite_of_mem_nhds (c i) (sideNeighborhoods i), ?_⟩
  intro y belongsToBox
  apply contained
  intro i _
  exact belongsToBox i (Set.mem_univ i)

/-- A polynomial that vanishes throughout a neighborhood is the zero polynomial. -/
private theorem eqZeroOfVanishesOnNeighborhood {s : ℕ} (N : MvPolynomial (Fin s) ℂ)
    {c : Fin s → ℂ} {U : Set (Fin s → ℂ)} (neighborhood : U ∈ nhds c)
    (vanishes : ∀ y ∈ U, MvPolynomial.eval y N = 0) : N = 0 := by
  obtain ⟨sides, infiniteSides, boxWithin⟩ := neighborhoodContainsInfiniteBox neighborhood
  apply MvPolynomial.funext_set sides infiniteSides
  intro y belongsToBox
  rw [map_zero]
  exact vanishes y (boxWithin belongsToBox)

-- project-04 · P.M04752 · lines 7–15 · w154765 · adapted
/-- Each neighborhood contains an evaluation point outside the polynomial's zero set. -/
theorem existsNonzeroEvaluationNear {s : ℕ} {N : MvPolynomial (Fin s) ℂ} (nonzero : N ≠ 0)
    {c : Fin s → ℂ} {U : Set (Fin s → ℂ)} (neighborhood : U ∈ nhds c) :
    ∃ y ∈ U, MvPolynomial.eval y N ≠ 0 := by
  classical
  by_contra! vanishes
  exact nonzero (eqZeroOfVanishesOnNeighborhood N neighborhood vanishes)

end NonzeroPolynomialNeighborhood
