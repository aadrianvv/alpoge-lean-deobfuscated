import RationalAbc.Lifts.Busemann
import RationalAbc.Lifts.ConvexBalls

/-!
# Concavity, recursive averages and sums on metric cones

These definitions finish the interfaces in P.M08252 and P.M70436.
They use the same Hadamard spaces and metric cones as the lift estimates.

The geodesic average at index n uses the first n + 1 points. To extend
it to the next index, move toward the new point by 1 / (n + 2).
A partial box sum instead starts at the vertex and appends one term
with the doubled midpoint operation, keeping the order of the terms.
The definition makes no associativity assumption.

P.M08252 also defines a squared-distance limit. For a ray of speed c,
the theorem `IsGeodesicRay.squaredDistanceLimit_eq` identifies it with
the negative of c times the distance-normalized Busemann function.
-/

open scoped NNReal

noncomputable section
namespace RationalAbcReading.Lifts

namespace HadamardSpace

variable {X : Type*} [MetricSpace X] [HadamardSpace X]

-- Project 11 · P.M08252 · lines 17–19
theorem exists_cn_point (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  exists_geodesic x y t

-- Project 11 · P.M08252 · lines 26–27
def GeodesicallyConcave (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * f x + t * f y ≤ f (geodesic x y t)

-- Project 11 · P.M08252 · lines 32–34
def inductiveMean (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => geodesic (inductiveMean x n) (x (n + 1)) (1 / (n + 2))

end HadamardSpace

namespace MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M70436 · lines 31–33
def partialBoxSum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => partialBoxSum x n ⊞₂ x n

end MetricCone

end RationalAbcReading.Lifts
