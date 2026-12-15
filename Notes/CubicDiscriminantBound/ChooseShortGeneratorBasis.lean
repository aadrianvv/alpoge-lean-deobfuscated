import Notes.CubicDiscriminantBound.ShortGeneratorProducts
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Choose a basis among the short generator products

Source: [project-03 P.M36681:403–416](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L403-L416).
A positive field degree is a successor, say m + 1. Generation as an
intermediate field is equivalent to generation as an algebra for these
algebraic elements. The products of length at most m therefore span.
Select a linearly independent subset with the same span and use the
subtype inclusion as a basis. Record its cardinality so the later
determinant has the correct size.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem numberFieldDegreeIsSuccessor {d : ℕ} (degree : Module.finrank ℚ F = d) :
    ∃ m : ℕ, d = m + 1 := by
  have degreePos : 0 < d := degree ▸ Module.finrank_pos
  exact ⟨d - 1, (Nat.sub_add_cancel (Nat.succ_le_of_lt degreePos)).symm⟩

/-- All elements of a number field are algebraic over the rationals, so
the intermediate-field hypothesis supplies the algebra generation needed
by the short-product spanning argument. -/
theorem algebraAdjoinTopOfGeneratorTuple {n : ℕ} (α : Fin n → F)
    (generates : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    Algebra.adjoin ℚ (Set.range α) = ⊤ := by
  have algebraicEntries : ∀ value ∈ Set.range α, IsAlgebraic ℚ value :=
    fun value _ => Algebra.IsAlgebraic.isAlgebraic value
  calc
    Algebra.adjoin ℚ (Set.range α) =
        (IntermediateField.adjoin ℚ (Set.range α)).toSubalgebra :=
      (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic algebraicEntries).symm
    _ = ⊤ := by rw [generates, IntermediateField.top_toSubalgebra]

/-- From a spanning set, select an independent subset and keep the basis
map equal to its inclusion. The cardinality uses the Fintype obtained
from the chosen basis, not a second choice of index set. -/
theorem existsIncludedBasisOfSpanTop (spanningSet : Set F)
    (spans : Submodule.span ℚ spanningSet = ⊤) :
    ∃ (entries : Set F) (basis : Basis entries ℚ F),
      entries ⊆ spanningSet ∧ (∀ i, basis i = (i : F)) ∧
        ∃ indexFintype : Fintype entries, @Fintype.card entries indexFintype = Module.finrank ℚ F := by
  obtain ⟨entries, entriesWithin, sameSpan, independent⟩ := exists_linearIndependent ℚ spanningSet
  have inclusionSpans : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : entries → F)) := by
    rw [Subtype.range_coe, sameSpan, spans]
  let basis := Basis.mk independent inclusionSpans
  let indexFintype := FiniteDimensional.fintypeBasisIndex basis
  let _ : Fintype entries := indexFintype
  refine ⟨entries, basis, entriesWithin, fun i => Basis.mk_apply independent inclusionSpans i,
    indexFintype, ?_⟩
  exact (Module.finrank_eq_card_basis basis).symm

/-- The selected basis consists of words of length at most m, and its
subtype index has the required cardinality m + 1. -/
theorem existsIncludedBasisOfShortGeneratorProducts {n m : ℕ} (α : Fin n → F)
    (degree : Module.finrank ℚ F = m + 1)
    (generates : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    ∃ (entries : Set F) (basis : Basis entries ℚ F),
      entries ⊆ generatorProductsUpTo α m ∧ (∀ i, basis i = (i : F)) ∧
        ∃ indexFintype : Fintype entries, @Fintype.card entries indexFintype = m + 1 := by
  have spans : Submodule.span ℚ (generatorProductsUpTo α m) = ⊤ := by
    simpa only [degree, Nat.add_sub_cancel] using
      shortGeneratorProductsSpan α (algebraAdjoinTopOfGeneratorTuple α generates)
  obtain ⟨entries, basis, shortEntries, basisIsInclusion, indexFintype, cardinality⟩ :=
    existsIncludedBasisOfSpanTop (generatorProductsUpTo α m) spans
  exact ⟨entries, basis, shortEntries, basisIsInclusion, indexFintype, cardinality.trans degree⟩

end CubicDiscriminantTeaching
