import RationalAbc.LocalEstimate.RelativeCells
import Mathlib.Tactic.NoncommRing

/-!
# Total length and strictness

Project 11, P.M96269 and P.M87874. Reading of Alpöge–Anonymous–Claude.
The total length is measured in one copy of the space. If a subspace
lies in another of the same length, strict monotonicity forces equality.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M96269 · lines 11–16, 43
section
namespace LinearSystems
universe u

namespace ValuedSpace
variable {R : Type} [CommRing R] (M : ValuedSpace.{u} R)
def unitLength (M : ValuedSpace.{u} R) : ℝ := subspaceLength (⊤ : M.Sub Unit)
end ValuedSpace
end LinearSystems
end

-- Project 11 · P.M87874 · lines 10–11, 68–69, 72–73
section
namespace LinearSystems
universe u
namespace ValuedSpace
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem eq_of_le_of_length_ge {A B : M.Sub ι} (h : A ≤ B) (h' : subspaceLength B ≤ subspaceLength A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (length_strictMono hlt).not_ge h'
end ValuedSpace
end LinearSystems
end

end RationalAbcReading.LocalGeometry
