import RationalAbc.LocalEstimate.VectorTranslations

/-!
# Universal Witt variables

Project 11, P.M44118:48. Apply the archived evaluation identity in local
notation, using the proof from the scalar calculus.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem ev_variables (Q : CoordPolynomial K dep) : ev K dep (wittVariables p dep K) Q = Q :=
  RationalAbcReading.Auxiliary.evalWitt_variables (p := p) (K := K) (dep := dep) Q

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
