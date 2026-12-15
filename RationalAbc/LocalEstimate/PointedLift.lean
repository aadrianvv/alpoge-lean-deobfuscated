import RationalAbc.LocalEstimate.PointedAction
import RationalAbc.LocalEstimate.WittLifting

/-!
# The pointed lift from the common polynomial family

Project 11, P.M72799:384–417. Reading of Alpöge–Anonymous–Claude.
PointedAction proves the grid argument with the operator lifting theorem
as a parameter. Supply the theorem of P.M91836. Its one pair of maps
works for every approximate action at these prime and depth parameters.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace PrimeGeometry.Estimates

theorem pointedLift : PointedLiftInput :=
  constructCellRepresentation LinearSystems.Coordinates.WittCoordinates.exists_witt_lifting

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
