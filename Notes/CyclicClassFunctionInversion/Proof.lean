module

public import P.Zeta.I.InducedCharacterStatements
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
Project-zeros P.M78042:95–137. A cyclic induced-character kernel is
supported on one conjugacy class. Its total mass follows from the
induced-character average. These two facts evaluate any function
constant on that class.
-/

namespace CyclicClassFunctionInversionTeaching

open ZetaTheory
open scoped Classical

noncomputable section

-- project-zeros · P.M78042 · lines 23–30 · w828331 · adapted
/-- A character of a finite group takes values in roots of unity of bounded order. -/
theorem finiteCharacterIndex (H : Type*) [Group H] [Finite H] :
    Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let values := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* values) :=
    Finite.of_injective _ DFunLike.coe_injective
  let restrict (χ : H →* ℂˣ) : H →* values := χ.codRestrict values fun h => by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  refine Finite.of_injective restrict ?_
  intro χ ψ same
  apply MonoidHom.ext
  intro h
  exact congrArg Subtype.val (congrArg (fun f : H →* values => f h) same)

-- project-zeros · P.M78042 · lines 38–41 · w682633 · adapted
@[instance_reducible]
def finiteCharacterEnumeration (H : Type*) [Group H] [Finite H] :
    Fintype (H →* ℂˣ) := by
  haveI := finiteCharacterIndex H
  exact Fintype.ofFinite _

attribute [local instance] finiteCharacterEnumeration

variable {G : Type} [Group G] [Fintype G]

-- project-zeros · P.M78042 · lines 100–103 · extracted definition · adapted
/-- Weight the induced characters by their conjugated values at the chosen representative. -/
private def classKernel (σ g : G) : ℂ :=
  ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
    starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      inducedCharacter (Subgroup.zpowers σ) ψ g

-- project-zeros · P.M78042 · lines 100–111 · adapted
private theorem kernelUsesOnlyChosenClass (orthogonality : cyclicInducedOrthogonality)
    (σ : G) (D : G → ℂ) (constantOnClass : ∀ c, D (c * σ * c⁻¹) = D σ) (g : G) :
    classKernel σ g * D g = classKernel σ g * D σ := by
  by_cases onClass : IsConj σ g
  · obtain ⟨c, conjugates⟩ := isConj_iff.mp onClass
    rw [← conjugates, constantOnClass c]
  · have kernelZero := orthogonality G σ g
    rw [finsum_eq_sum_of_fintype, ite_eq_right onClass] at kernelZero
    change classKernel σ g = 0 at kernelZero
    simp [kernelZero]

-- project-zeros · P.M78042 · lines 99 and 112–123 · adapted
private theorem kernelTotalMass (average : inducedCharacterAverage) (σ : G) :
    ∑ g : G, classKernel σ g = (Fintype.card G : ℂ) := by
  let H := Subgroup.zpowers σ
  have groupOrderNonzero : (Nat.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have totalInduced (ψ : H →* ℂˣ) :
      ∑ g : G, inducedCharacter H ψ g =
        if ψ = 1 then (Fintype.card G : ℂ) else 0 := by
    have normalized := average G H ψ
    calc
      _ = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G, inducedCharacter H ψ g) := by
        rw [← mul_assoc, mul_inv_cancel₀ groupOrderNonzero, one_mul]
      _ = _ := by
        rw [normalized]
        split_ifs <;> simp [Nat.card_eq_fintype_card]
  -- First sum over G. The character average then keeps only the trivial character.
  calc
    _ = ∑ ψ : H →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        (if ψ = 1 then (Fintype.card G : ℂ) else 0) := by
      unfold classKernel
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [← Finset.mul_sum, totalInduced ψ]
    _ = _ := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro ψ _ notTrivial
        rw [ite_eq_right notTrivial, mul_zero]
      · simp

-- project-zeros · P.M78042 · lines 95–137 · w283381 · adapted
theorem recoverClassValueByInducedCharacters (orthogonality : cyclicInducedOrthogonality)
    (average : inducedCharacterAverage) (σ : G) (D : G → ℂ)
    (constantOnClass : ∀ c, D (c * σ * c⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, inducedCharacter (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  calc
    _ = ∑ g, classKernel σ g * D g := by
      simp only [classKernel, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ = ∑ g, classKernel σ g * D σ :=
      Finset.sum_congr rfl fun g _ => kernelUsesOnlyChosenClass orthogonality σ D constantOnClass g
    _ = (∑ g, classKernel σ g) * D σ := by
      rw [Finset.sum_mul]
    _ = (Fintype.card G : ℂ) * D σ := by
      rw [kernelTotalMass average σ]

end
end CyclicClassFunctionInversionTeaching
