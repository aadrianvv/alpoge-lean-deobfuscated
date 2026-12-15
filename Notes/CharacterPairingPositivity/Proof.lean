module

public import P.Zeta.I.InducedCharacterStatements
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Character pairing against a positive-type kernel

Project `project-zeros`, `P.M33210:17–85` (adapted). The identity term makes the
orbit Gram matrix positive definite; its inverse then supplies a sum of scalar
correlations for the character. The positive-type test applies to each of them.
-/

namespace CharacterPairingPositivityTeaching

open scoped Classical ComplexOrder
open Module Matrix

/-- A rank-one matrix tests the quadratic form inside a trace.
    Source: `P.M33210:17–23` (`w997435`). -/
theorem trace_mul_outerProduct {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    (A * vecMulVec v (star v)).trace = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- Summing the coordinates of two rows inserts the Gram factor `B * Bᴴ`.
    Source: `P.M33210:25–35` (`w903981`). -/
theorem rowCorrelation_eq_gram {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    ∑ j, (star v ᵥ* (A * B)) j * starRingEnd ℂ ((star v ᵥ* B) j) =
      star v ⬝ᵥ ((A * (B * Bᴴ)) *ᵥ v) := by
  change (star v ᵥ* (A * B)) ⬝ᵥ star (star v ᵥ* B) = _
  rw [star_vecMul, star_star, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]

-- Project zeros · P.M33210 · lines 52–60 · adapted
/-- The other Gram summands only need to be positive semidefinite. -/
private theorem orbitGram_posDef {G n : Type*} [Group G] [Fintype G]
    [Fintype n] [DecidableEq n]
    (M : G → Matrix n n ℂ) (mapIdentity : M 1 = 1) : (∑ g, M g * (M g)ᴴ).PosDef := by
  have restPos : (∑ g ∈ (Finset.univ : Finset G).erase 1, M g * (M g)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun g _ => Matrix.posSemidef_self_mul_conjTranspose (M g)
  have splitIdentity : (∑ g, M g * (M g)ᴴ) =
      1 + ∑ g ∈ (Finset.univ : Finset G).erase 1, M g * (M g)ᴴ := by
    calc
      (∑ g, M g * (M g)ᴴ) =
          M 1 * (M 1)ᴴ + ∑ g ∈ (Finset.univ : Finset G).erase 1, M g * (M g)ᴴ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))).symm
      _ = _ := by rw [mapIdentity, conjTranspose_one, mul_one]
  -- The identity has a strictly positive quadratic form on every nonzero vector.
  rw [splitIdentity]
  exact Matrix.PosDef.one.add_posSemidef restPos

-- Project zeros · P.M33210 · lines 61–75 · adapted
/-- All the matrix algebra yields a single finite family of test functions on the group. -/
private theorem traceAsOrbitCorrelations {G n : Type*} [Group G] [Fintype G]
    [Fintype n] [DecidableEq n]
    (M : G → Matrix n n ℂ) (mapIdentity : M 1 = 1)
    (mapProduct : ∀ g h, M (g * h) = M g * M h) :
    ∃ (m : ℕ) (φ : Fin m × n → G → ℂ), ∀ σ,
      (M σ).trace = ∑ i, ∑ τ, φ i (σ * τ) * starRingEnd ℂ (φ i τ) := by
  let gram : Matrix n n ℂ := ∑ τ, M τ * (M τ)ᴴ
  have gramPos : gram.PosDef := orbitGram_posDef M mapIdentity
  obtain ⟨m, v, invExpansion⟩ :=
    Matrix.posSemidef_iff_eq_sum_vecMulVec.mp gramPos.inv.posSemidef
  have gramInv : gram * gram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp gramPos.isUnit)
  let φ : Fin m × n → G → ℂ := fun i g => (star (v i.1) ᵥ* M g) i.2
  refine ⟨m, φ, fun σ => ?_⟩
  have insertIdentity : (M σ).trace = (M σ * gram * gram⁻¹).trace := by
    rw [Matrix.mul_assoc, gramInv, Matrix.mul_one]
  rw [insertIdentity, invExpansion, Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- First sum the coordinates of each row, then sum the orbit Gram terms.
  rw [trace_mul_outerProduct, Finset.sum_comm]
  simp only [φ, mapProduct, rowCorrelation_eq_gram]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec]
  simp only [gram, Matrix.mul_sum]

/-- Every representation character pairs nonnegatively (in real part) with a
    positive-type function. Source: `P.M33210:40–85` (`w081724`). -/
theorem characterPairing_nonnegative : ZetaTheory.characterPositivity := by
  intro G _ _ V _ _ _ ρ θ positiveType
  let basis := Module.finBasis ℂ V
  let M : G → Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    fun g => LinearMap.toMatrix basis basis (ρ g)
  have matrixIdentity : M 1 = 1 := by
    simp only [M, map_one, LinearMap.toMatrix_one]
  have matrixProduct (g h : G) : M (g * h) = M g * M h := by
    simp only [M, map_mul, Module.End.mul_eq_comp]
    exact LinearMap.toMatrix_comp basis basis basis _ _
  have characterTrace (g : G) : ρ.character g = (M g).trace :=
    LinearMap.trace_eq_matrix_trace ℂ basis (ρ g)
  obtain ⟨m, φ, traceCorrelation⟩ := traceAsOrbitCorrelations M matrixIdentity matrixProduct
  have pairingAsTests : ∑ g, θ g * ρ.character g =
      ∑ i, ∑ σ, θ σ * ∑ τ, φ i (σ * τ) * starRingEnd ℂ (φ i τ) := by
    simp_rw [characterTrace, traceCorrelation, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [pairingAsTests, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => positiveType (φ i)

end CharacterPairingPositivityTeaching
