import P.Roth.S.SubspaceArithmeticCorollaries
import P.Roth.S.SimpleRecurrenceStepData
import SkolemPositivity.EffectiveSignThreshold

/-!
# Supplying the archive's proved arithmetic inputs

The sign cutoff uses two computable families of bounds: an infinite-place
estimate for exponential sums and a discriminant bound in terms of generators.
This module takes their existing proofs from the archive and feeds them to
the teaching construction. It does not add either estimate as a hypothesis
to the final positivity statement. The sign argument can be read separately
in `SkolemPositivity.EffectiveSignThreshold`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2

-- This is the existing proof used on line 111 of project-03 P.M05302.
theorem importedInfinitePlaceBounds : ComputableInfinitePlaceSumBounds :=
  simple_data_computable

-- This is the existing proof used on line 112 of project-03 P.M05302.
theorem importedDiscriminantBounds : ComputableGeneratorDiscriminantBounds :=
  cube_bound_computable_exists

-- Project 03 · P.M05302 · lines 109–116 · adapted
theorem computableSignAgreement (canonicalClasses : ClassFormCanonical)
    (effectiveData : AlgebraicDataBoundEffective) : ComputableSignAgreementThreshold :=
  computableSignAgreementFromArithmetic importedInfinitePlaceBounds importedDiscriminantBounds
    canonicalClasses effectiveData

end SkolemPositivityTeaching
