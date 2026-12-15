/- Reading edition
Combines shear estimates, Witt translation approximation and embedded coordinate
compatibility to derive the uniform model condition and then block torus approximation.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

theorem uniform_models_of_witt_translation (hAffineReduction : AffineTorusApproximationReduction) (hShearApprox2 : TorusPairApproximationOfShears)
    (product : WittTranslationApproximation) (levels : EmbeddedCoordPairCompatibility) (base : EmbeddedPairLastDigitAgreement) :
    ForAllAdmissibleSchemes fun S U lam _ => WittProductLineApproximation S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.hScaledBound8; omega
  obtain ⟨hLevelInput, hLevelAux⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := hAffineReduction p W (o + 1) _ ξ _ (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) (fun y => (X.slopeGrading y).map hφ)
    hξ.2 hξ.1.1 hLevelInput hLevelAux
  have hNextLevel := hShearApprox2 p W (o + 1) _ ξ _ _ odd hξ.1.1 hLevelInput T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 hLevelInput hNextLevel z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem block_torus_of_translation_estimates (hAffineReduction : AffineTorusApproximationReduction) (hShearApprox2 : TorusPairApproximationOfShears)
    (product : WittTranslationApproximation) (levels : EmbeddedCoordPairCompatibility) (base : EmbeddedPairLastDigitAgreement) (hBlockTorus : BlockTorusOfUniformModels) :
    BlockTorusOfLevelCompatibility := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact hBlockTorus p W Dg S U lam m hU hI ok full agree
    (uniform_models_of_witt_translation hAffineReduction hShearApprox2 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates
