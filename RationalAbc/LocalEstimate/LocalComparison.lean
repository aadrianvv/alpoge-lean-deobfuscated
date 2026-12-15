import RationalAbc.LocalEstimate.ScaleComparison
import RationalAbc.LocalEstimate.ThresholdExtensionInput
import RationalAbc.LocalEstimate.RelativeBounds
import RationalAbc.LocalEstimate.PointedLiftInput

/-!
# Comparing polynomial constraints and the sampled length

The point constraint cuts out polynomials with a prescribed order of
vanishing. A weight constraint cuts out a subspace of low degree.
A stronger constraint gives a smaller subspace, so interpreting a join
of constraints takes the intersection of their subspaces.

For the upper bound, every low-weight polynomial that meets the
vanishing conditions along the list must vanish at z. The relative
length is then at most 1/k. A polynomial surviving at z with enough
multiples in the constraint subspace gives the lower bound of 1.

The sampling hypothesis supplies Gaussian data for admissible labels
and, at odd primes, eventual grid approximations for the same model.
Existence of witnesses for the rule inequality remains a separate step.
This result concerns the length of an already sampled word.

Project 11, P.M35199, P.M67108 and P.M57609.
-/

noncomputable section
open Filter MeasureTheory
open scoped NNReal BigOperators
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates LinearSystems.Coordinates.GaussianGrid
open LinearSystems.Coordinates.WittCoordinates LinearSystems.ResidueGeometry

namespace PrimeGeometry.Vanishing

variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def atomSpace : Constraint ι V → Submodule (PrimeFieldClosure p) (truncatedSpace p dep (PrimeFieldClosure p) N)
  | .t z T θ => (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight T) (θ * N)).comap (truncatedSpace p dep (PrimeFieldClosure p) N).subtype
  | .c ω γ => (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (truncatedSpace p dep (PrimeFieldClosure p) N).subtype

def constraintSpace : LatticeExpression (Constraint ι V) → Submodule (PrimeFieldClosure p) (truncatedSpace p dep (PrimeFieldClosure p) N)
  | .atom a => atomSpace p dep N y a
  | .sup x x' => constraintSpace x ⊓ constraintSpace x'
  | .inf x x' => constraintSpace x ⊔ constraintSpace x'

end PrimeGeometry.Vanishing

namespace PrimeGeometry.Estimates
def logRadius (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def auxiliaryHeight (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2) *
  (128 * n ^ 3 * logRadius (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)

section
variable {ι V : Type}

def perturbAtom (e : ℝ) : Constraint ι V → Constraint ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
structure LengthLaws [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weightBelow p dep (PrimeFieldClosure p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) (y v)) (indicatorWeight T) ((c - a - 2 * e) * N)) →
      ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (thresholdJoin w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : LatticeExpression (Constraint ι V)) (F : CoordPolynomial (PrimeFieldClosure p) dep), T.Nonempty → 3 * e ≤ a →
    K.everyAtom (Constraint.boundedBy k) → leafCount K ≤ k → ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) (y z)) F ≠ 0 →
    (∀ G ∈ weightBelow p dep (PrimeFieldClosure p) 1 (3 * e * N), ∃ h : F * G ∈ truncatedSpace p dep (PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : truncatedSpace p dep (PrimeFieldClosure p) N) ∈ Vanishing.constraintSpace p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end

/-- Data for admissible labels, plus approximations on every sufficiently fine grid. -/
def SamplingHypothesis {p : ℕ} [Fact p.Prime] [NeZero p] {W : Sampling.PrimeModel p} {n : ℕ}
    (ζ : ResidueFamily W n) (κ : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (j : B → ℕ) (E : B × Bool → Sampling.Sample → ZMod (p ^ n)),
    (∀ β, j β < n) → Sampling.UniformSample (fun ω α => E α ω) →
    ∃ d : GaussianData ζ κ j E, p ≠ 2 → ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (Approximation d.gaussianModel D c)

def LocalEstimateAt (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : LocalScales, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : Sampling.PrimeModel p) (ζ : ResidueFamily W n) (σ : ℝ)
      (X : ResidueEvaluation.ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      SamplingHypothesis ζ (σ ^ 2) → Sampling.UniformSample (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      LengthLaws p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        ValuedLattice.rel (ResidueEvaluation.evalWord s ζ X σ y (x.map (perturbAtom (1 / E)))) (ResidueEvaluation.evalWord s ζ X σ y (x'.map (perturbAtom (1 / E))))

def LocalUnitInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : CoordPolynomial (PrimeFieldClosure p) dep) (x : ℝ), ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) z) F ≠ 0 →
  ∃ H ∈ weightAtMost p dep (PrimeFieldClosure p) 1 x, G - F * H ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) z) (indicatorWeight Finset.univ) x
def ConstraintTransferInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : LatticeExpression (Constraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ Vanishing.constraintSpace p dep ((1 - e) * N) y K,
    F.1 ∈ polynomialConstraint p dep N ((1 - e) * N) (((K.map (perturbAtom e)).map (ResidueEvaluation.mapConstraint y')).map (relaxAtom e))
def ParameterBoundsInput : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = logRadius (c * n) → b = Fintype.card (Coordinate dep) →
  F = auxiliaryHeight c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * gaussianMassConstant dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F
def LocalComparisonInput : Prop := ScaleInequalities → ThresholdExtensionInput → ApproximateLiftInput → PointedLiftInput → RelativeUpperBound →
  RelativeLowerBound → LocalUnitInput → ConstraintTransferInput → ParameterBoundsInput → LocalEstimateAt auxiliaryHeight

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
