/- Reading edition
Defines five sufficient conditions for Gaussian Witt action approximation involving torus
expansions, ordered products, sheared frames, cone decomposition, and indicator eigen
estimates.
-/

import P.NumberFields.S.ShearedWittIndicatorConePart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields MetricCone

def TorusOperatorExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)} {κ : ℝ}
  (X : TorusOrbits m Ω κ) {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : WittOperatorExpansion (n := m + 1) (fun z => (X.slopeGrading z).map h) D c,
      ∀ ξ, u.U ξ = wittTorusProduct (fun z => (X.slopeGrading z).map h) D ξ

def WittProductActionConstruction : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) (d : GaussianFiltrationData ζ κ j E)
  (D c : ℕ) (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c),
    ∃ w : ApproximateWittAction d.interp D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = orderedProd fun β => ((u β).U (ξ β)).1

def ShearedIdentityFrame : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → ResidueClosureWittVectors p), IsFrame2 (Matrix.of (G.survives dep y fun α : G.IsPlaneNorm dep => Pi.single α (1 : ResidueClosureWittVectors p)))

def ShearedIndicatorConeDecomposition : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (ξ : WittFrameCombination W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (y : ι → ResidueClosureWittVectors p) (hj : ∀ β : WittPolynomials.CoordIndex dep, β.1.2 < n), WittFrameCombinationLaws ζ ξ κ → Uniform2 (fun ω α => E α ω) →
    IsFrame2 (Matrix.of (G.survives dep y fun α : G.IsPlaneNorm dep => Pi.single α (1 : ResidueClosureWittVectors p))) →
    shearedIndicatorCone ξ E y ∅ = 0 ∧ ∀ (β : WittPolynomials.CoordIndex dep) (T : Finset (WittPolynomials.CoordIndex dep)), β ∉ T →
      shearedIndicatorCone ξ E y (insert β T) =
        ξ E (blockPairRow β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ shearedIndicatorCone ξ E y T

def OrderedProductIndicatorEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → SampleDomain → ZMod (p ^ n)) (d : GaussianFiltrationData ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, WittOperatorExpansion (d.shearedGrading β) D c) (ξ : WittPolynomials.CoordinateFamily p σ (PrimeFieldClosure2 p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, IsEigen ((u β).U (ξ β)).1 (d.shearedGrading β 0).up (t β) ε) →
    ∀ T, IsEigen (orderedProd fun β => ((u β).U (ξ β)).1) (shearedFiltration ζ j E 0 (ratIndicator T) 0) (cone T) (T.card * ε)

def GaussianApproximationReduction : Prop :=
  TorusOperatorExpansion → WittProductActionConstruction → ShearedIdentityFrame → ShearedIndicatorConeDecomposition → OrderedProductIndicatorEstimate → gaussianWittActionApproximation

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
