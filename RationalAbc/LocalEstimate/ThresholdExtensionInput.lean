import RationalAbc.LocalEstimate.GaussianData

/-!
# Extending a fixed Gaussian model

A threshold extension must add the tail bounds while keeping the original
cell model. The last equality is why estimates about the extension can be
used for the given data without changing the evaluation map.

This is the input required by the local comparison. Constructing it from
the laws of the Gaussian coordinates is a separate step.

Project 11, P.M57609, lines 12–14.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates.GaussianGrid
namespace PrimeGeometry.Estimates

def ThresholdExtensionInput : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : Sampling.PrimeModel p) (n : ℕ)
  (ζ : ResidueGeometry.ResidueFamily W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → Sampling.Sample → ZMod (p ^ n)) (d : GaussianData ζ κ j E), ∃ X : ModelWithTails p W.M j κ, X.toGaussianModel = d.gaussianModel
end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
