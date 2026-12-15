import RationalAbc.LocalEstimate.FiltrationApproximation
import RationalAbc.LocalEstimate.ValuedSubspaces
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# The probability space for weighted residue families

Each slot (i, j) carries a uniform digit with i + 2 possible values.
Taking a product over j supplies independent copies for each alphabet
size. A local random variable reads only finitely many digits. It is
uniform when each value has probability 1 divided by the size of its
target type. For a tuple of residues the uniformity condition is on
the entire tuple.

A residue family turns a finite list of random residues modulo pⁿ
and a weight per residue and digit into a lattice filtration.
Being such a function imposes no additivity or distributional laws.
The extension argument will ask for those separately.

The prime model retains the valued space used in this interface.
The source model in P.M35644 carries additional structure.
-/

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace RationalAbcReading.LocalGeometry.LinearSystems

-- Project 11 · P.M64137 · lines 13–15, 21–27 and 31–33
class Alphabet (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def SampleSlot : Type := ℕ × ℕ
instance : DecidableEq SampleSlot := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : Alphabet SampleSlot := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [Alphabet N] [DecidableEq N]

abbrev ProductSample : Type := (n : N) → Fin (Alphabet.size n)

variable {N}

instance (n : N) : NeZero (Alphabet.size n) := ⟨by have := Alphabet.two_le n; omega⟩

namespace Sampling
-- Project 11 · P.M27058 · lines 13, 15–18, 23–25 and 29–31
abbrev Sample := ProductSample SampleSlot
def sampleMeasure : Measure Sample :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (Alphabet.size m))).toMeasure
instance : IsProbabilityMeasure sampleMeasure := by unfold sampleMeasure; infer_instance
def probability (A : Sample → Prop) : ℝ := sampleMeasure.real {ω | A ω}
section Defs
variable {Γ Δ Θ : Type}
def Loc (Z : Sample → Γ) : Prop := ∃ I : Finset SampleSlot, DependsOn Z (I : Set SampleSlot)
def UniformSample [Fintype Γ] (E : Sample → Γ) : Prop := Loc E ∧ ∀ c, probability (fun ω => E ω = c) = 1 / Fintype.card Γ
def Indep (Z : Sample → Γ) (Z' : Sample → Δ) : Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, probability (fun ω => Z ω = c ∧ Z' ω = z) = probability (fun ω => Z ω = c) * probability (fun ω => Z' ω = z)
end Defs

/-- The underlying space of the model at p in P.M51185, line 16.
Use the projection M to specialize every construction here to the
full model from P.M35644. -/
structure PrimeModel (p : ℕ) [Fact p.Prime] where
  M : ValuedSpace.{0} (AlgebraicClosure (ZMod p))

end Sampling

namespace ResidueGeometry
open Sampling
variable {p : ℕ} [Fact p.Prime] [NeZero p]

-- Project 11 · P.M46990 · lines 34–35
def ResidueFamily (W : Sampling.PrimeModel p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → Sample → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.UnitFiltration

end ResidueGeometry
end RationalAbcReading.LocalGeometry.LinearSystems
