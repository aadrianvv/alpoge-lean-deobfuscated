/- Reading edition
Defines implications from compatible column gradings through affine and translation
approximations to Witt product estimates, together with conditions identifying the initial
orbit filtration.
-/

import P.NumberFields.A.AffineWittTorusApproximationPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

def AffineTorusApproximationReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ :
      WittFrameCombination W n) (κ : ℝ)
    (Z X : SampleDomain → ZMod (p ^ n)) (L : ZMod (p ^ n) → GradingRep W.M), WittFrameCombinationLaws ζ ξ κ → WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => shearedPair Z X 0 b ω) → (∀ z, ColumnTorusCompatibility ζ ξ (shearedPair Z X z) false (L z)) →
    AffineTorusApproximation ξ (shearedPair Z X 0) L

def TorusPairApproximationOfShears : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
    (V : Bool → SampleDomain → ZMod (p ^ n)) (L : ZMod (p ^ n) → GradingRep W.M), p ≠ 2 → WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => V b ω) → AffineTorusApproximation ξ V L → TorusTranslationApproximation ξ V L

def WittTranslationApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (m : ℕ) (ζ : PrimePowerCombination W (m + 1))
      (ξ : WittFrameCombination W (m + 1))
    (V : Bool → SampleDomain → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → GradingRep W.M), WittFrameBaseLaws ζ ξ →
    Uniform2 (fun ω b => V b ω) → TorusTranslationApproximation ξ V L → ∀ (z y : ResidueClosureWittVectors p)
        (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : ResidueClosureWittVectors p, (WittVector.frobenius)^[D + m] x = z →
        ControlledApprox (unitAction2 (wittTorusProduct L D x) • ξ V (pairRow y) a) (ξ V (pairRow (y + z)) a) (c / (p : ℝ) ^ D)

def EmbeddedCoordPairCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (X :
      TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 :
        LevelVector p o)) 0 b ω) ∧
    ∀ z, ColumnTorusCompatibility (S.trivial_of_quartic_vanish (indicatorWeight U) (o + 1)) ξ (shearedPair
        (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) z) false
      ((X.slopeGrading z).map hφ)

def EmbeddedPairLastDigitAgreement : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (X :
      TorusOrbits o Ω (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), IsAdmissibleFrameCombination S U lam o ξ →
    (∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
    ((X.slopeGrading 0).map hφ).up =
      ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 :
          LevelVector p o)) 0) (pairRow 0) (Pi.single ((), Fin.last o) 1)

def BlockTorusOfUniformModels : Prop := ForAllAdmissibleSchemes fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ compositeMap, IsAdmissibleFrameCombination S U lam o compositeMap) → (RowLevelCompatibility S U lam m fun _ =>
      True) → WittProductLineApproximation S U lam →
    ∀ ξ, IsAdmissibleFrameCombination S U lam m ξ → blockTorusApproximation (S.trivial_of_quartic_vanish
        (indicatorWeight U) (m + 1)) ξ (logInner p (indicatorWeight U) (indicatorWeight U))

end ArithmeticCore.NumberFields.AuxiliaryEstimates
