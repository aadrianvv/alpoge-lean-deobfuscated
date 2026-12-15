/- Reading edition
Defines sheared coordinate pairs and approximation conditions relating torus actions to
affine transformations, translations and Witt product actions on frame combinations.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def pairRow (y : ResidueClosureWittVectors p) : Matrix Unit Bool (ResidueClosureWittVectors p) := Matrix.of fun _ b => if b then y else 1

def shearedPair (Z X : SampleDomain → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → SampleDomain → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def AffineTorusApproximation (ξ : WittFrameCombination W n) (V : Bool → SampleDomain → ZMod (p ^ n)) (L : ZMod (p ^ n) →
    GradingRep W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PrimeFieldClosure p)ˣ) (y : ResidueClosureWittVectors p) (a : Unit × Fin n → ℝ≥0),
    HasGeometricApproximation p (fun D => unitAction2 ((L z).tor p D (inverseFrobeniusUnit D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow ((z.val : ResidueClosureWittVectors p) + WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) :
          PrimeFieldClosure p) * (y - (z.val : ResidueClosureWittVectors p)))) a)

def TorusTranslationApproximation (ξ : WittFrameCombination W n) (V : Bool → SampleDomain → ZMod (p ^ n)) (L :
    ZMod (p ^ n) → GradingRep W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PrimeFieldClosure p) (y : ResidueClosureWittVectors p) (a : Unit × Fin n → ℝ≥0),
    HasGeometricApproximation p (fun D => unitAction2 (conjugatedTorusPair L D w (inverseIterateFrobenius D t)) • ξ V (pairRow y) a)
      (ξ V (pairRow (y + WittVector.teichmuller p t * (w.val : ResidueClosureWittVectors p))) a)

def WittProductLineApproximation {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p))
      (X : TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
        ∀ z : ResidueClosureWittVectors p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : ResidueClosureWittVectors p, (WittVector.frobenius)^[D + o] x = z →
        ControlledApprox (unitAction2 (wittTorusProduct (fun y => (X.slopeGrading y).map hφ) D x) •
            ((X.slopeGrading 0).map hφ).up)
          (ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 :
              LevelVector p o)) 0) (pairRow z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
