import RationalAbc.LocalEstimate.Boxes
import RationalAbc.LocalEstimate.GeometryLifts
import RationalAbc.LocalEstimate.RelativeBox
import RationalAbc.LocalEstimate.RelativeCoefficientProjections
import RationalAbc.LocalEstimate.RelativeCoordinate
import RationalAbc.LocalEstimate.RelativeLower
import RationalAbc.LocalEstimate.RelativeMonomials
import RationalAbc.LocalEstimate.RelativeProjection
import RationalAbc.LocalEstimate.RelativeThresholds
import RationalAbc.LocalEstimate.RelativeUpper
import RationalAbc.LocalEstimate.RelativeWeights
import RationalAbc.LocalEstimate.Scale
import RationalAbc.LocalEstimate.Slab
import RationalAbc.LocalEstimate.TranslatedSpan

/-!
# Both relative length estimates in the measured model

This corollary assembles the two middle arguments of the final application
in project 11, P.M57609:124–128 (Alpöge–Anonymous–Claude). Each bound is
universal over scaled models. In particular the proof still takes the
model and the vanishing or containment hypothesis of the respective bound.
Constructing such models and passing to a limit are separate steps.

The scale, Gaussian and duality lemmas already have short proofs in
LocalEstimate. To use them on the concrete model, specialize both box
records to the prescribed parameters and transfer the hypotheses field
by field. The resulting scalar inequalities and polynomial spaces agree
by definition.
-/

namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates

private theorem relative_scale : ScaleInequalities := by
  intro b n a e σ P h hP
  subst P
  exact LocalEstimate.scale_inequalities b n a e σ _
    ⟨h.blocks, h.order, h.tolerance, h.tail, h.large⟩ rfl

private theorem relative_boxes : BoxMeasureBounds := by
  intro ι _ _ dep n a e σ P hdep h hP
  subst P
  exact LocalEstimate.box_bounds_of_scale LocalEstimate.scale_inequalities ι dep n a e σ _
    hdep ⟨h.blocks, h.order, h.tolerance, h.tail, h.large⟩ rfl

private theorem relative_span : TranslatedSpanInput := by
  intro p _ ι _ _ dep π E h
  exact LocalEstimate.point_in_translated_span p ι dep π E
    ⟨h.surj, h.ker, h.point_constant, h.map_point, h.map_weight⟩

/-- The upper bound pays a single error of 5b/σ. The lower bound pays
that error once per leaf plus one further copy for passage to the kernel. -/
theorem bothRelativeBounds : RelativeUpperBound ∧ RelativeLowerBound := by
  have weights := liftWeightBounds relative_scale
  have thresholds := liftThresholdBounds relative_scale monomial_shift_and_units
    liftLengthBounds LocalEstimate.slab_measure_bound weights
  have word := liftWordBounds relative_scale liftLengthBounds weights thresholds
  have single := coordinateKernelBound relative_scale liftLengthBounds
  have kernel := boxKernelLowerBound relative_scale relative_boxes single
  have vanish := low_weight_projection_vanishes relative_scale weights
  exact ⟨upperRelativeBound relative_scale monomial_shift_and_units liftLengthBounds
           weights thresholds word relative_span,
         lowerRelativeBound relative_scale monomial_shift_and_units liftLengthBounds
           weights constructCoefficientProjections thresholds word kernel vanish⟩

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
