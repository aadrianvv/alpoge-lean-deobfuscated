import RationalAbc.LocalEstimate.LocalComparison

/-!
# The two relative bounds give the local estimate

Reading of Alpöge–Anonymous–Claude, project 11, P.M57609.
Each input below is a separate proposition. The lower estimate needs
projection, box and low-weight bounds. The upper estimate uses the
translated span. Both estimates use the same weight, threshold and
lattice-word bounds. This theorem records the dependency order. Its
last input makes the comparison with the polynomial constraints.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace PrimeGeometry.Estimates

-- P.M57609:104
def BoxReduction : Prop := ScaleInequalities → BoxMeasureBounds

-- P.M57609:118–128
theorem assembleLocalEstimate (extend : ThresholdExtensionInput) (uniform : UniformLiftInput) (trace : TraceInput) (approximate : ApproximateLiftReduction)
    (cells : PointedLiftInput) (shift : ShiftAndUnits) (res : ProjectionInput) (len : LiftLengthInput) (scale : ScaleInequalities)
    (slab : SlabBound) (box : BoxReduction) (weight : WeightBoundInput) (threshold : ThresholdBoundInput) (word : WordBoundInput)
    (block : CoordinateKernelInput) (kernel : BoxKernelInput) (low : LowWeightInput) (point : TranslatedSpanInput)
    (upper : UpperBoundInput) (lower : LowerBoundInput) (unit : LocalUnitInput) (transfer : ConstraintTransferInput) (bound : ParameterBoundsInput)
    (glue : LocalComparisonInput) : LocalEstimateAt auxiliaryHeight :=
  have hf := weight scale
  have hn := threshold scale shift len slab hf
  have hw := word scale len hf hn
  glue scale extend (approximate uniform trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (low scale hf)) unit transfer bound

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
