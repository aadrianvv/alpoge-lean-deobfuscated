import RationalAbc.LocalEstimate.GridAssembly
import RationalAbc.LocalEstimate.LocalComparison

/-!
# From one-slot data to the sampling input

The block images, Gaussian model and single-slot data must be supplied
for each uniform sample. GridAssembly converts the single-slot eventual
bounds to a single natural numerator for the entire grid. The model
used for that approximation is the one retained in the threshold data.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
open LinearSystems LinearSystems.Coordinates.GaussianGrid

theorem sampling_of_grid_inputs {p : ℕ} [Fact p.Prime] [NeZero p] {W : Sampling.PrimeModel p}
    {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    (make : ∀ {B : Type} [Fintype B] [DecidableEq B] (j : B → ℕ)
      (E : B × Bool → Sampling.Sample → ZMod (p ^ n)), (∀ β, j β < n) →
      Sampling.UniformSample (fun ω α => E α ω) → Nonempty (GridInputs ζ κ j E)) :
    SamplingHypothesis ζ κ := by
  intro B _ _ j E hj hE
  obtain ⟨d⟩ := make j E hj hE
  exact ⟨d.blocks.toGaussianData d.modelInputs, d.eventual_approximation⟩

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
