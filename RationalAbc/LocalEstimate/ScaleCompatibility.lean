import RationalAbc.LocalEstimate.ResidueEvaluation
import RationalAbc.LocalEstimate.GaussianData

/-!
# Five laws required for changing the scale

The word evaluation has two parameters A and ε. On passing to the
Gaussian model at scale σ the outer threshold is Aσ and the normalizing
threshold is Nσ. LocalScales.N defines N = ε/A. The band width is
ε times this scaled normalizing threshold.

The first four identities compare the envelope, its boundary and the
two kinds of constraint. The fifth is arithmetic. Replacing an integer
by its canonical representative modulo pⁿ preserves the translated
weight space when each coordinate has depth at most n. The proof in
ScaleComparison uses equality of the truncated Witt points.

Project 11, P.M60705. The Gaussian input supplies its evaluation law
explicitly. These five conclusions do not assume that such data exist.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems.Coordinates.GaussianGrid

open MeasureTheory
open scoped NNReal
namespace PrimeGeometry.ResidueEvaluation
open LinearSystems
open LinearSystems.Coordinates (LocalScales)
structure ScaleCompatibility : Prop where
  eval_envelope : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)} (d : GaussianData ζ κ (slotLevel dep) E) {σ : ℝ} {s : LocalScales}
    {P : BoxParameters}, Nonempty (Digit dep) → P.A = s.A * σ →
      (LocalScales.envelope dep s (V := ι → ZMod (p ^ n))).eval (residueStep ζ E σ) = d.gaussianModel.M P
  eval_boundary : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)} (d : GaussianData ζ κ (slotLevel dep) E) {σ : ℝ} {s : LocalScales}
    {P : BoxParameters}, Nonempty (Digit dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
      (LocalScales.boundaryWord dep s (V := ι → ZMod (p ^ n))).eval (residueStep ζ E σ) = d.gaussianModel.boundarySpace P
  eval_point_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)} (d : GaussianData ζ κ (slotLevel dep) E) {σ : ℝ} {s : LocalScales}
    {P : BoxParameters}, Nonempty (Digit dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (LocalScales.constraintWord dep s (.t z T θ)).eval (residueStep ζ E σ) =
        d.gaussianModel.M P ⊓ d.gaussianModel.Y (fun β => ((z β.1.1).val : ℤ)) (nonnegativeIndicator (coordinatesOverSlots dep T)) 0
          ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.gaussianModel.boundarySpace P
  eval_weight_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
    {E : ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)} (d : GaussianData ζ κ (slotLevel dep) E) {σ : ℝ} {s : LocalScales}
    {P : BoxParameters}, Nonempty (Digit dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (LocalScales.constraintWord dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (residueStep ζ E σ) =
        d.gaussianModel.M P ⊓ d.gaussianModel.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.gaussianModel.boundarySpace P
  translatedWeightAbove_residue : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      Coordinates.WittCoordinates.translatedWeightAbove dep (PrimeFieldClosure p)
          (Coordinates.WittCoordinates.integerWittPoint p (PrimeFieldClosure p) y) w θ =
        Coordinates.WittCoordinates.translatedWeightAbove dep (PrimeFieldClosure p)
          (Coordinates.WittCoordinates.integerWittPoint p (PrimeFieldClosure p)
            fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ

end PrimeGeometry.ResidueEvaluation

end RationalAbcReading.LocalGeometry
