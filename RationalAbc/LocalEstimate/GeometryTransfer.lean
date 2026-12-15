import RationalAbc.LocalEstimate.LocalComparison
import RationalAbc.LocalEstimate.Division
import RationalAbc.LocalEstimate.Height
import RationalAbc.LocalEstimate.Transfer

/-!
# Moving the polynomial estimates to the common geometry

Project 11, P.M57609:91–101. Reading of Alpöge–Anonymous–Claude.
The scalar proofs use a separate copy of the syntax of constraints.
Translate both sorts of atom and recurse on the expression tree. Each
semantics turns a join into an intersection and a meet into a sum.
The second induction also commutes with rescaling the threshold,
replacing the point and relaxing the threshold again.

The division and numerical height bounds use the same underlying
polynomial and arithmetic definitions on both sides.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates (LatticeExpression)
namespace PrimeGeometry.Estimates

theorem division_input : LocalUnitInput := LocalEstimate.local_division

theorem height_input : ParameterBoundsInput := LocalEstimate.explicit_height_bounds

section
variable {ι V : Type}

/-- Change only the names of the two constructors. -/
private def scalarAtom : Constraint ι V → LocalEstimate.Constraint ι V
  | .t z T θ => .atPoint z T θ
  | .c ω γ => .weightCut ω γ

private def scalarWord : LatticeExpression (Constraint ι V) →
    LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)
  | .atom a => .atom (scalarAtom a)
  | .sup X Y => .sup (scalarWord X) (scalarWord Y)
  | .inf X Y => .inf (scalarWord X) (scalarWord Y)

variable [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)

private theorem truncated_eq (N : ℝ) (y : V → ι → ℤ) (X : LatticeExpression (Constraint ι V)) :
    Vanishing.constraintSpace p dep N y X =
      LocalEstimate.truncatedConstraints p dep N y (scalarWord X) := by
  induction X with
  | atom a => cases a <;> rfl
  | sup X Y hX hY => exact congrArg₂ (· ⊓ ·) hX hY
  | inf X Y hX hY => exact congrArg₂ (· ⊔ ·) hX hY

omit [Fintype ι] in
private theorem cutoff_eq (N N' e : ℝ) (y : V → ι → ℤ) (X : LatticeExpression (Constraint ι V)) :
    polynomialConstraint p dep N N'
      (((X.map (perturbAtom e)).map (ResidueEvaluation.mapConstraint y)).map (relaxAtom e)) =
    LocalEstimate.cutoffConstraints p dep N N'
      ((((scalarWord X).map (LocalEstimate.rescaleConstraint e)).map
        (LocalEstimate.mapPoint y)).map (LocalEstimate.adjustThreshold e)) := by
  induction X with
  | atom a => cases a <;> rfl
  | sup X Y hX hY => exact congrArg₂ (· ⊓ ·) hX hY
  | inf X Y hX hY => exact congrArg₂ (· ⊔ ·) hX hY

end

theorem transfer_input : ConstraintTransferInput := by
  intro p _ ι V _ _ dep N e y y' X hy F hF
  rw [truncated_eq] at hF
  rw [cutoff_eq]
  exact LocalEstimate.transfer_congruent_points p ι V dep N e y y' (scalarWord X) hy F hF

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
