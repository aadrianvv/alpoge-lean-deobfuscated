import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
A finite extension of rank at most d gives a fixed width-d coordinate
block for each entry of a tuple. The decoder uses only the actual basis
slots, and the lift fills any unused slots with zeros from the base field.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

namespace LinearBasisDescent

private def padCoordinates {Ω : Type} [Zero Ω] {r d : ℕ}
    (values : Fin r → Ω) (j : Fin d) : Ω :=
  if withinBasis : j.val < r then values ⟨j.val, withinBasis⟩ else 0

private theorem basisSlotsRecoverCoordinates {Ω : Type} [Zero Ω] {r d : ℕ}
    (values : Fin r → Ω) (width : r ≤ d) (j : Fin r) :
    padCoordinates values (j.castLE width) = values j := by
  simp [padCoordinates, j.isLt]

-- Project 04 · P.M93769 · lines 61–71 · adapted
/-- One fixed linear decoder recovers every tuple over the finite extension from
coordinates in the base field, with a block of length d for each entry. -/
theorem existsPaddedLinearDecoder {k : Type} [Field k] {N d : ℕ}
    {Ω : Type} [Field Ω] [Algebra Ω k] (K : IntermediateField Ω k)
    (rankBound : Module.rank Ω K ≤ d) :
    ∃ decoder : (Fin (N * d) → k) →ₗ[k] Fin N → k,
      ∀ x, (∀ i, x i ∈ K) →
        ∃ lifted, decoder lifted = x ∧ ∀ j, lifted j ∈ range (algebraMap Ω k) := by
  have : Module.Finite Ω K :=
    Module.rank_lt_aleph0_iff.mp (rankBound.trans_lt Cardinal.natCast_lt_aleph0)
  have width : Module.finrank Ω K ≤ d := Module.finrank_le_of_rank_le rankBound
  let basis := Module.finBasis Ω K
  let slots : Fin N × Fin d ≃ Fin (N * d) := finProdFinEquiv
  let decoder : (Fin (N * d) → k) →ₗ[k] Fin N → k :=
    LinearMap.pi fun i =>
      ∑ j : Fin (Module.finrank Ω K), (basis j : k) • LinearMap.proj (slots (i, j.castLE width))
  refine ⟨decoder, fun x inExtension => ?_⟩
  let coordinates (i : Fin N) : Fin (Module.finrank Ω K) → Ω :=
    basis.repr (⟨x i, inExtension i⟩ : K)
  let baseValue (slot : Fin (N * d)) : Ω :=
    padCoordinates (coordinates (slots.symm slot).1) (slots.symm slot).2
  let lifted (slot : Fin (N * d)) : k := algebraMap Ω k (baseValue slot)
  have readBasisSlot (i : Fin N) (j : Fin (Module.finrank Ω K)) :
      lifted (slots (i, j.castLE width)) = algebraMap Ω k (coordinates i j) := by
    simp only [lifted, baseValue, Equiv.symm_apply_apply, basisSlotsRecoverCoordinates]
  refine ⟨lifted, ?_, fun slot => ⟨baseValue slot, rfl⟩⟩
  funext i
  -- In each block, sum the basis vectors with their original coordinates.
  refine Eq.trans ?_ (congrArg K.val (basis.sum_repr (⟨x i, inExtension i⟩ : K)))
  simp only [decoder, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, readBasisSlot, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm

end LinearBasisDescent
