import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Lean.Elab.Tactic.Omega

/-!
# Short products span a generated number field

The span of products of length at most k contains 1. Multiplying by a
generator takes this span into the span for k + 1. If the two spans are
equal, the earlier span is invariant under every generator; the scalars
preserving it form a subalgebra and therefore include the generated field.
Applying each scalar to 1 shows that a stationary span is already the
whole field.

Consequently, as long as the span is proper, its dimension rises at every
step. Starting with dimension at least one, in field degree d this gives
the full span by length d - 1.

Source: [project-03 P.M36681, lines 301–302 and 328–398](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L301-L398).
This is the bounded-length spanning step, not the discriminant estimate.
-/

namespace CubicDiscriminantTeaching

-- Project 03 · P.M36681 · lines 301–302
/-- Products of at most the specified number of entries, with repetition allowed. -/
def generatorProductsUpTo {F : Type} [Field F] {n : ℕ} (generators : Fin n → F) (lengthBound : ℕ) : Set F :=
  {value | ∃ word : List (Fin n), word.length ≤ lengthBound ∧ value = (word.map generators).prod}

-- Project 03 · P.M36681 · lines 335–343, factored
private theorem multiplyGeneratorAdvancesSpan {F : Type} [Field F] [Algebra ℚ F] {n : ℕ}
    (generators : Fin n → F) (lengthBound : ℕ) (index : Fin n) {value : F}
    (inSpan : value ∈ Submodule.span ℚ (generatorProductsUpTo generators lengthBound)) :
    generators index * value ∈ Submodule.span ℚ (generatorProductsUpTo generators (lengthBound + 1)) := by
  induction inSpan using Submodule.span_induction with
  | mem product inProducts =>
    obtain ⟨word, lengthLe, rfl⟩ := inProducts
    exact Submodule.subset_span ⟨index :: word, Nat.succ_le_succ lengthLe, by simp⟩
  | zero => simp
  | add left right _ _ leftInNext rightInNext =>
    rw [mul_add]
    exact add_mem leftInNext rightInNext
  | smul scalar product _ productInNext =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ scalar productInNext

-- Project 03 · P.M36681 · lines 344–369, using the subalgebra of preserving scalars
private def scalarsPreservingSpan {F : Type} [Field F] [Algebra ℚ F] (space : Submodule ℚ F) :
    Subalgebra ℚ F where
  carrier := {a | ∀ x ∈ space, a * x ∈ space}
  mul_mem' := by
    intro a b aPreserves bPreserves x inSpace
    rw [mul_assoc]
    exact aPreserves _ (bPreserves x inSpace)
  add_mem' := by
    intro a b aPreserves bPreserves x inSpace
    rw [add_mul]
    exact add_mem (aPreserves x inSpace) (bPreserves x inSpace)
  zero_mem' := by
    intro x _
    rw [zero_mul]
    exact space.zero_mem
  one_mem' := by
    intro x inSpace
    simpa only [one_mul] using inSpace
  algebraMap_mem' := by
    intro scalar x inSpace
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact space.smul_mem scalar inSpace

private theorem generatorStabilityForcesFullSpan {F : Type} [Field F] [Algebra ℚ F] {n : ℕ}
    (generators : Fin n → F) (generates : Algebra.adjoin ℚ (Set.range generators) = ⊤)
    (space : Submodule ℚ F) (oneInSpace : (1 : F) ∈ space)
    (stableUnderGenerators : ∀ i x, x ∈ space → generators i * x ∈ space) : space = ⊤ := by
  have generatorsPreserve : Set.range generators ⊆ (scalarsPreservingSpan space : Set F) := by
    rintro _ ⟨index, rfl⟩
    exact stableUnderGenerators index
  have generatedScalarsPreserve : Algebra.adjoin ℚ (Set.range generators) ≤ scalarsPreservingSpan space :=
    Algebra.adjoin_le generatorsPreserve
  rw [eq_top_iff]
  intro y _
  have fieldElement : y ∈ Algebra.adjoin ℚ (Set.range generators) := by
    rw [generates]
    exact Algebra.mem_top
  have preserves : y ∈ scalarsPreservingSpan space := generatedScalarsPreserve fieldElement
  change ∀ x ∈ space, y * x ∈ space at preserves
  simpa only [mul_one] using preserves 1 oneInSpace

-- Project 03 · P.M36681 · lines 328–398
/-- Products of length at most d - 1 span a number field of degree d. -/
theorem shortGeneratorProductsSpan {F : Type} [Field F] [NumberField F] {n : ℕ}
    (generators : Fin n → F) (generates : Algebra.adjoin ℚ (Set.range generators) = ⊤) :
    Submodule.span ℚ (generatorProductsUpTo generators (Module.finrank ℚ F - 1)) = ⊤ := by
  let productSpan : ℕ → Submodule ℚ F := fun lengthBound =>
    Submodule.span ℚ (generatorProductsUpTo generators lengthBound)
  have nextIncludes (lengthBound : ℕ) : productSpan lengthBound ≤ productSpan (lengthBound + 1) :=
    Submodule.span_mono fun _ ⟨word, lengthLe, valueEq⟩ => ⟨word, Nat.le_succ_of_le lengthLe, valueEq⟩
  have oneInProductSpan (lengthBound : ℕ) : (1 : F) ∈ productSpan lengthBound :=
    Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
  -- If the product span stops growing, every generator preserves it.
  have stableProductSpanIsFull {lengthBound : ℕ} (sameProductSpan : productSpan (lengthBound + 1) = productSpan lengthBound) :
      productSpan lengthBound = ⊤ := by
    apply generatorStabilityForcesFullSpan generators generates (productSpan lengthBound) (oneInProductSpan lengthBound)
    intro index x inProductSpan
    rw [← sameProductSpan]
    exact multiplyGeneratorAdvancesSpan generators lengthBound index inProductSpan
  have strictGrowth {lengthBound : ℕ} (proper : productSpan lengthBound ≠ ⊤) :
      productSpan lengthBound < productSpan (lengthBound + 1) :=
    lt_of_le_of_ne (nextIncludes lengthBound) fun stationary => proper (stableProductSpanIsFull stationary.symm)
  -- A proper product span has had no stationary step: each earlier rank was smaller.
  have rankBeforeFull (lengthBound : ℕ) :
      productSpan lengthBound ≠ ⊤ → lengthBound + 1 ≤ Module.finrank ℚ (productSpan lengthBound) := by
    induction lengthBound with
    | zero =>
      intro _
      have nonzeroProductSpan : productSpan 0 ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨1, oneInProductSpan 0, one_ne_zero⟩
      have positiveRank : Module.finrank ℚ (productSpan 0) ≠ 0 :=
        fun rankZero => nonzeroProductSpan (Submodule.finrank_eq_zero.mp rankZero)
      omega
    | succ previousBound previousRankBound =>
      intro proper
      have previousProper : productSpan previousBound ≠ ⊤ := by
        intro previousFull
        exact proper (top_le_iff.mp (previousFull ▸ nextIncludes previousBound))
      have previousRank := previousRankBound previousProper
      have rankGrows := Submodule.finrank_lt_finrank_of_lt (strictGrowth previousProper)
      omega
  let degree := Module.finrank ℚ F
  have degreePositive : 0 < degree := Module.finrank_pos
  change productSpan (degree - 1) = ⊤
  by_contra proper
  have rankAtLeastDegree : degree ≤ Module.finrank ℚ (productSpan (degree - 1)) := by
    have rankLower := rankBeforeFull (degree - 1) proper
    rwa [Nat.sub_add_cancel degreePositive] at rankLower
  have rankEqualsDegree : Module.finrank ℚ (productSpan (degree - 1)) = degree :=
    le_antisymm (Submodule.finrank_le (productSpan (degree - 1))) rankAtLeastDegree
  exact proper (Submodule.eq_top_of_finrank_eq rankEqualsDegree)

end CubicDiscriminantTeaching
