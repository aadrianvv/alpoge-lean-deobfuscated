import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
The precise statement data for the cubic generator-discriminant theorem.
The relative height multiplies the local factors; its logarithm is divided
by the field degree only when forming the absolute logarithmic height.
These definitions are compared with the reading edition in Check.lean.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

-- Project 03 · P.M47247 · line 14
def finiteTupleNorm {n : ℕ} (place : FinitePlace F) (tuple : Fin n → F) : ℝ :=
  ⨆ j : Fin n, place (tuple j)

-- Project 03 · P.M47247 · line 12
def infiniteTupleNorm {n : ℕ} (place : InfinitePlace F) (tuple : Fin n → F) : ℝ :=
  ⨆ j : Fin n, place (tuple j)

-- Project 03 · P.M47247 · lines 16–17
def relativeTupleMultiplicativeHeight {n : ℕ} (tuple : Fin n → F) : ℝ :=
  (∏ place : InfinitePlace F, infiniteTupleNorm place tuple ^ place.mult) *
    ∏ᶠ place : FinitePlace F, finiteTupleNorm place tuple

-- Project 03 · P.M47247 · lines 19–21
def generatorAbsoluteLogHeight {n : ℕ} (α : Fin n → F) : ℝ :=
  Real.log (relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F)) /
    (Module.finrank ℚ F : ℝ)

-- Project 03 · P.M83133 · line 9
def cubicDiscriminantCoefficient (_generatorCount fieldDegree : ℕ) : ℕ :=
  2 * fieldDegree ^ 3

-- Project 03 · P.M44426 · lines 139–141
def generatorDiscriminantBound (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      Real.log |(discr F : ℝ)| ≤ C * (1 + generatorAbsoluteLogHeight α)

-- Project 03 · P.M44426 · line 144
def GeneratorDiscriminantBounds (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ n d : ℕ, generatorDiscriminantBound n d (C n d)

end CubicDiscriminantTeaching
