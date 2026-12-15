import RationalAbc.LocalEstimate.ResidueFamily
import RationalAbc.LocalEstimate.RelativeModel

/-!
# Substituting words at the local scale

The alphabet consists of point constraints and weight constraints.
The expressions are binary trees of joins and meets. Substitution
preserves the tree and replaces each leaf with a new expression.
Evaluation after substitution is just evaluation with the new
interpretation of each leaf. This also preserves a property of
all the leaves when each replacement has that property.

The two positive parameters A and ε determine N = ε / A.
The bound k controls the real thresholds and requires a point
constraint to use at least one coordinate.
-/

open scoped NNReal BigOperators
noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M41727 · lines 36, 47–52, 63–68 and 147–156
namespace LinearSystems.Coordinates
namespace LatticeExpression
variable {α β γ : Type}
def meetList (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) : LatticeExpression α := l.foldr inf x₀
section Evaluation
variable {L : Type*} [Lattice L] (f : α → L)
theorem eval_substitute (h : β → L) (g : α → LatticeExpression β) (x : LatticeExpression α) : (x.substitute g).eval h = x.eval fun a => (g a).eval h := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) ih ih'
theorem eval_map (h : β → L) (g : α → β) (x : LatticeExpression α) : (x.map g).eval h = x.eval (h ∘ g) := eval_substitute h _ x
theorem everyAtom.substitute {q : α → Prop} {q' : β → Prop} {g : α → LatticeExpression β} (h : ∀ a, q a → (g a).everyAtom q') {x : LatticeExpression α}
    (hx : x.everyAtom q) : (x.substitute g).everyAtom q' := by
  induction x with
  | atom a => exact h a hx
  | sup x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
  | inf x y ih ih' => exact ⟨ih hx.1, ih' hx.2⟩
end Evaluation
end LatticeExpression

structure LocalScales where
  A : ℝ
  ε : ℝ
  A_pos : 0 < A
  ε_pos : 0 < ε

namespace LocalScales
variable (s : LocalScales)
def N : ℝ := s.ε / s.A
theorem N_pos : 0 < s.N := div_pos s.ε_pos s.A_pos
end LocalScales
end LinearSystems.Coordinates

-- Project 11 · P.M56484 · lines 18–22
namespace PrimeGeometry
namespace Constraint
variable {ι V : Type}
def boundedBy (k : ℕ) : Constraint ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
end Constraint
end PrimeGeometry

end RationalAbcReading.LocalGeometry
