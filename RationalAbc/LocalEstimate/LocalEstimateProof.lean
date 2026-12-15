import RationalAbc.LocalEstimate.CombineLocalBounds
import RationalAbc.LocalEstimate.EstimateAssembly
import RationalAbc.LocalEstimate.GeometryTransfer
import RationalAbc.LocalEstimate.PointedLift
import RationalAbc.LocalEstimate.ThresholdConstruction
import RationalAbc.LocalEstimate.TraceApproximation
import RationalAbc.LocalEstimate.TraceCells
import RationalAbc.LocalEstimate.UniformGrid

/-!
# The local estimate at the explicit auxiliary height

Reading of Alpöge–Anonymous–Claude, project 11, P.M02305.
The proof applies 24 results to the assembly theorem. LocalEstimateAt
quantifies over admissible depths and bounds. It chooses the scales before
the prime and the data. For a positive leaf budget k, the sampling and
uniformity hypotheses and the two inequalities (k+1)F² ≤ σ and σ³ ≤ p
give the length laws at tolerance 1/E. Here F is the auxiliary height.
The theorem does not itself construct the residue data.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace PrimeGeometry.Estimates

-- P.M50915. The two box records agree at the prescribed parameters.
theorem scale_input : ScaleInequalities := by
  intro b n a e σ P h hP
  subst P
  exact LocalEstimate.scale_inequalities b n a e σ _
    ⟨h.blocks, h.order, h.tolerance, h.tail, h.large⟩ rfl

-- P.M38660. Transfer the given scale estimate back to the scalar record.
theorem box_reduction : BoxReduction := by
  intro scale
  have scalar : LocalEstimate.ScaleInequalities := by
    intro b n a e σ P h hP
    subst P
    exact scale b n a e σ _ ⟨h.blocks, h.order, h.tolerance, h.tail, h.large⟩ rfl
  intro ι _ _ dep n a e σ P hdep h hP
  subst P
  exact LocalEstimate.box_bounds_of_scale scalar ι dep n a e σ _
    hdep ⟨h.blocks, h.order, h.tolerance, h.tail, h.large⟩ rfl

-- P.M30284. Supply the five laws of the same duality map.
theorem translated_span_input : TranslatedSpanInput := by
  intro p _ ι _ _ dep π E h
  exact LocalEstimate.point_in_translated_span p ι dep π E
    ⟨h.surj, h.ker, h.point_constant, h.map_point, h.map_weight⟩

-- P.M02305:28–31
theorem local_estimate : LocalEstimateAt auxiliaryHeight :=
  @assembleLocalEstimate
    threshold_extension uniformFiniteGridLift traceOfCellSets
    assembleApproximateLifts pointedLift monomial_shift_and_units
    constructCoefficientProjections liftLengthBounds scale_input
    LocalEstimate.slab_measure_bound box_reduction liftWeightBounds
    liftThresholdBounds liftWordBounds coordinateKernelBound
    boxKernelLowerBound low_weight_projection_vanishes translated_span_input
    upperRelativeBound lowerRelativeBound division_input
    transfer_input height_input combineLocalBounds

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
