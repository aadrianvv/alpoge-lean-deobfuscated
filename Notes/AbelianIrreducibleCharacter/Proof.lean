module
public import P.Zeta.I.InducedCharacterPredicates
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Why an irreducible commutative representation has a linear character

An eigenspace of one action map is invariant under every commuting action map.
Irreducibility then makes the action scalar. These scalars multiply because
the scalar embedding into the endomorphism ring is injective.
-/

namespace AbelianIrreducibleCharacterTeaching

open ZetaTheory Module
open scoped Classical

-- project-zeros · P.M31136 · lines 17–35 · adapted
/-- An eigenvalue gives a nonzero eigenspace, and commutativity makes that
eigenspace invariant under the entire representation. -/
theorem actionIsScalar {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W) (hirr : isIrreducibleRep τ)
    (commute : ∀ a b : H, a * b = b * a) (a : H) :
    ∃ c : ℂ, ∀ v : W, τ a v = c • v := by
  have : Nontrivial W := hirr.1
  obtain ⟨c, eigenvalue⟩ := Module.End.exists_eigenvalue (τ a)
  let eigenspace := Module.End.eigenspace (τ a) c
  have eigenspaceNonzero : eigenspace ≠ ⊥ := Module.End.hasEigenvalue_iff.1 eigenvalue
  have eigenspaceInvariant (h : H) (u : W) (inEigenspace : u ∈ eigenspace) :
      τ h u ∈ eigenspace := by
    change u ∈ Module.End.eigenspace (τ a) c at inEigenspace
    change τ h u ∈ Module.End.eigenspace (τ a) c
    rw [Module.End.mem_eigenspace_iff] at inEigenspace ⊢
    calc
      τ a (τ h u) = τ h (τ a u) := by
        rw [← Module.End.mul_apply, ← map_mul, commute a h, map_mul, Module.End.mul_apply]
      _ = c • τ h u := by rw [inEigenspace, map_smul]
  have eigenspaceTop : eigenspace = ⊤ :=
    (hirr.2 eigenspace eigenspaceInvariant).resolve_left eigenspaceNonzero
  refine ⟨c, fun v => Module.End.mem_eigenspace_iff.1 ?_⟩
  change v ∈ eigenspace
  rw [eigenspaceTop]
  exact Submodule.mem_top

-- project-zeros · P.M31136 · lines 37–53 · adapted
/-- A nonzero vector spans an invariant line when every action map is scalar. -/
theorem dimensionOneOfScalarAction {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (τ : Representation ℂ H W) (hirr : isIrreducibleRep τ)
    (scalarAction : ∀ a : H, ∃ c : ℂ, ∀ v : W, τ a v = c • v) :
    finrank ℂ W = 1 := by
  have : Nontrivial W := hirr.1
  obtain ⟨w, wNonzero⟩ := exists_ne (0 : W)
  let line := ℂ ∙ w
  have lineNonzero : line ≠ ⊥ := by
    intro lineZero
    have inLine : w ∈ line := Submodule.mem_span_singleton_self w
    rw [lineZero, Submodule.mem_bot] at inLine
    exact wNonzero inLine
  have lineInvariant (h : H) (u : W) (inLine : u ∈ line) : τ h u ∈ line := by
    obtain ⟨c, actsByScalar⟩ := scalarAction h
    rw [actsByScalar]
    exact Submodule.smul_mem _ _ inLine
  have lineTop : line = ⊤ := (hirr.2 line lineInvariant).resolve_left lineNonzero
  have dimensionLine : finrank ℂ line = 1 := finrank_span_singleton (K := ℂ) wNonzero
  rw [lineTop] at dimensionLine
  simpa using dimensionLine

-- project-zeros · P.M31136 · lines 57–80 · adapted
/-- Recover the scalars as a monoid hom into the complex units, and read the
character as the trace of their action on a one-dimensional space. -/
theorem irreducibleCharacterIsLinear {H : Type} [Group H] [Fintype H] {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : isIrreducibleRep τ) (commute : ∀ a b : H, a * b = b * a) :
    ∃ ψ : H →* ℂˣ, ∀ h : H, τ.character h = ψ h := by
  have : Nontrivial W := hirr.1
  choose c actsByScalar using actionIsScalar τ hirr commute
  let scalarEnd := algebraMap ℂ (Module.End ℂ W)
  have scalarEndInjective : Function.Injective scalarEnd := scalarEnd.injective
  have actionInScalarRange (h : H) : τ h = scalarEnd (c h) := by
    ext v
    simpa only [scalarEnd, Module.algebraMap_end_apply] using actsByScalar h v
  -- Check the group laws after the faithful scalar embedding.
  have scalarOne : c 1 = 1 := by
    apply scalarEndInjective
    calc
      scalarEnd (c 1) = τ 1 := (actionInScalarRange 1).symm
      _ = 1 := map_one τ
      _ = scalarEnd 1 := (map_one scalarEnd).symm
  have scalarMul (a b : H) : c (a * b) = c a * c b := by
    apply scalarEndInjective
    calc
      scalarEnd (c (a * b)) = τ (a * b) := (actionInScalarRange (a * b)).symm
      _ = τ a * τ b := map_mul τ a b
      _ = scalarEnd (c a) * scalarEnd (c b) := by rw [actionInScalarRange a, actionInScalarRange b]
      _ = scalarEnd (c a * c b) := (map_mul scalarEnd (c a) (c b)).symm
  let φ : H →* ℂ := { toFun := c, map_one' := scalarOne, map_mul' := scalarMul }
  have dimensionOne : finrank ℂ W = 1 :=
    dimensionOneOfScalarAction τ hirr fun a => ⟨c a, actsByScalar a⟩
  refine ⟨φ.toHomUnits, fun h => ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  change LinearMap.trace ℂ W (τ h) = c h
  rw [actionInScalarRange]
  change LinearMap.trace ℂ W (algebraMap ℂ (Module.End ℂ W) (c h)) = c h
  rw [Module.algebraMap_end_eq_smul_id, map_smul, LinearMap.trace_id, dimensionOne,
    Nat.cast_one, smul_eq_mul, mul_one]

end AbelianIrreducibleCharacterTeaching
