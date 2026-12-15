import SkolemPositivity.CoreStatement
import SkolemPositivity.ArithmeticInputs

/-!
# Published Skolem Positivity statement

The teaching core exposes two computable arithmetic inputs because their
proofs bring in a substantially larger dependency tree. This wrapper
provides both from the original archive proofs rather than adding them
as hypotheses of the published theorem.
-/

namespace SkolemPositivityTeaching

/-- All ten clauses at MIT's unchanged published type, with no additional hypotheses. -/
theorem skolemPositivity : SkolemPositivity.Statement :=
  skolemPositivityFromArithmetic importedInfinitePlaceBounds importedDiscriminantBounds

end SkolemPositivityTeaching
