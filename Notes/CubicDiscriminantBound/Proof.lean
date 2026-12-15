import Notes.CubicDiscriminantBound.ChooseShortGeneratorBasis
import Notes.CubicDiscriminantBound.IntegralShortGeneratorBasis
import Notes.CubicDiscriminantBound.IntegralBasisDiscriminantEstimate
import Notes.CubicDiscriminantBound.CubicDiscriminantFromDeterminant

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField Module

-- Project 03 · P.M36681 · lines 400–494 · adapted
/-- The cubic bound holds under the original generating-tuple hypothesis. -/
theorem cubicGeneratorDiscriminantBoundReadably :
    GeneratorDiscriminantBounds cubicDiscriminantCoefficient := by
  intro n d F _ _ degree α generates
  classical
  obtain ⟨m, rfl⟩ := numberFieldDegreeIsSuccessor degree
  obtain ⟨entries, basis, shortEntries, basisIsInclusion, indexFintype, cardinality⟩ :=
    existsIncludedBasisOfShortGeneratorProducts α degree generates
  let _ : Fintype entries := indexFintype
  let scaled := scaleBasisByCommonDenominator α m basis
  have scaledValues := scaleShortGeneratorBasisApply α m basis basisIsInclusion
  have integralEntries := scaledShortGeneratorBasisIntegral α m basis basisIsInclusion shortEntries
  let H := relativeTupleMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F)
  have heightGeOne : 1 ≤ H := oneLePaddedRelativeTupleHeight α
  have entryBound : ∀ (embedding : F →ₐ[ℚ] ℂ) i, ‖embedding (scaled i)‖ ≤ H ^ m :=
    embeddingScaledBasisNormLeHeightPower α scaled scaledValues shortEntries
  have determinantBound :=
    fieldDiscriminantAbsLeScaledBasisBound scaled H cardinality integralEntries entryBound
  exact logFieldDiscriminantLeCubicHeightFromDeterminant α H degree rfl heightGeOne determinantBound

end CubicDiscriminantTeaching
