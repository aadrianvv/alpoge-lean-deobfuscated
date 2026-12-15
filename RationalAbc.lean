import RationalAbc.Membership
import RationalAbc.WeightedPoint.StagePredicates
import RationalAbc.Cutoff
import RationalAbc.LogGap
import RationalAbc.PrimeSelection
import RationalAbc.LocalEstimate.Choice
import RationalAbc.LocalEstimate.LengthBridge
import RationalAbc.LocalEstimate.ConstraintSpaces
import RationalAbc.LocalEstimate.Normalization
import RationalAbc.LocalEstimate.ShiftCost
import RationalAbc.LocalEstimate.BoxGrowth
import RationalAbc.GaussianHeight
import RationalAbc.LocalEstimate.CountedMass
import RationalAbc.LocalEstimate.GaussianRegression
import RationalAbc.LocalEstimate.ThresholdRegression
import RationalAbc.LocalEstimate.Division
import RationalAbc.LocalEstimate.Transfer
import RationalAbc.LocalEstimate.TranslatedSpan
import RationalAbc.LocalEstimate.Pairing
import RationalAbc.LocalEstimate.GridShifts
import RationalAbc.LocalEstimate.LiftLength
import RationalAbc.LocalEstimate.FiltrationMetric
import RationalAbc.LocalEstimate.FiltrationApproximation
import RationalAbc.LocalEstimate.WittLiftData
import RationalAbc.LocalEstimate.GeometryLifts
import RationalAbc.LocalEstimate.MeasuredCompletion
import RationalAbc.LocalEstimate.LowWeightProjection
import RationalAbc.LocalEstimate.CellMeasures
import RationalAbc.LocalEstimate.ConeEmbedding
import RationalAbc.LocalEstimate.GaussianGridLifts
import RationalAbc.LocalEstimate.GridCoefficients
import RationalAbc.LocalEstimate.MomentBounds
import RationalAbc.LocalEstimate.RelativeBounds
import RationalAbc.LocalEstimate.TensorSpan
import RationalAbc.LocalEstimate.TraceApproximation
import RationalAbc.LocalEstimate.TraceCells
import RationalAbc.LocalEstimate.TraceLimits
import RationalAbc.LocalEstimate.TraceProducts
import RationalAbc.LocalEstimate.FiltrationCuts
import RationalAbc.LocalEstimate.SpectralCells
import RationalAbc.LocalEstimate.SlotExpansion
import RationalAbc.LocalEstimate.PrimeCosts
import RationalAbc.LocalEstimate.SlotSeries
import RationalAbc.LocalEstimate.BlockMotion
import RationalAbc.LocalEstimate.GridSampling
import RationalAbc.LocalEstimate.TraceInterval
import RationalAbc.LocalEstimate.GaussianCuts
import RationalAbc.LocalEstimate.SlotProducts
import RationalAbc.LocalEstimate.LocalEstimateProof
import RationalAbc.LocalEstimate.ThresholdBlocks
import RationalAbc.LocalEstimate.ThresholdConstruction
import RationalAbc.LocalEstimate.ScaleComparison
import RationalAbc.LocalEstimate.PointedLift
import RationalAbc.LocalEstimate.GaussianCouplings
import RationalAbc.LocalEstimate.GaussianData
import RationalAbc.LocalEstimate.FiltrationBounds
import RationalAbc.LocalEstimate.QuotientMetric
import RationalAbc.LocalEstimate.DualCoefficients
import RationalAbc.LocalEstimate.OperatorLiftExistence
import RationalAbc.LocalEstimate.GaussianCombinations
import RationalAbc.LocalEstimate.JointCells
import RationalAbc.LocalEstimate.ResidueEvaluation
import RationalAbc.LocalEstimate.CharacterValues
import RationalAbc.LocalEstimate.FrobeniusDescent
import RationalAbc.LocalEstimate.GradedCoefficients
import RationalAbc.LocalEstimate.WeightSupports
import RationalAbc.LocalEstimate.CellFiltrations
import RationalAbc.LocalEstimate.StripGrid
import RationalAbc.LocalEstimate.UniformGrid
import RationalAbc.LocalEstimate.WittCharacter
import RationalAbc.LocalEstimate.PointedAction
import RationalAbc.Certificates
import RationalAbc.Elimination.Support
import RationalAbc.Elimination.IdealPowerDerivative
import RationalAbc.Elimination.PolynomialDependence
import RationalAbc.Elimination.SubspaceReduction
import RationalAbc.Elimination.BoxRemainder
import RationalAbc.Elimination.WeightedRemainder
import RationalAbc.Elimination.WeightedFiltration
import RationalAbc.Elimination.ProductWeights
import RationalAbc.Elimination.EliminateVariable
import RationalAbc.Elimination.IdealPowerReduction
import RationalAbc.Elimination.IdealPowerDescent
import RationalAbc.Elimination.IrreducibleFactor
import RationalAbc.Elimination.OneSlotGrid
import RationalAbc.Elimination.FrobeniusObstruction
import RationalAbc.Elimination.HomogeneousLiftLevelZero
import RationalAbc.Elimination.SingleCoordinateWitt
import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.WeightedSimplexCount
import RationalAbc.Elimination.SlotSlice
import RationalAbc.Elimination.WittCharacterCoefficients
import RationalAbc.Elimination.OneSlotCriterion
import RationalAbc.Elimination.TranslatedDerivative
import RationalAbc.Elimination.DerivativePowerSlotSpan
import RationalAbc.Elimination.DerivativeBaseChange
import RationalAbc.Elimination.FirstDerivativeOriginal
import RationalAbc.Elimination.GridSubstitution
import RationalAbc.Elimination.UnivariateCoordinate
import RationalAbc.Elimination.SaturatedIterateDeterminant
import RationalAbc.Elimination.ComplementTranslation
import RationalAbc.Elimination.WittRepresentationConvolution
import RationalAbc.LocalAssembly
import RationalAbc.RuleSizes
import RationalAbc.SizeConstruction
import RationalAbc.FiniteBoxLaw
import RationalAbc.LiftAddition
import RationalAbc.LevelAssembly
import RationalAbc.LevelSystems
import RationalAbc.WitnessSelection
import RationalAbc.RankSelection
import RationalAbc.TupleCoupling
import RationalAbc.RankAtoms
import RationalAbc.FrameSamples
import RationalAbc.IntegerSupply
import RationalAbc.RankStability
import RationalAbc.RankDensity
import RationalAbc.RecursiveGrid.Rounding
import RationalAbc.Elimination.StrictRegularRepresentation
import RationalAbc.Elimination.WittRepresentationPrimeShift
import RationalAbc.Elimination.ConjugatedCoordinateOperator
import RationalAbc.Elimination.TopCoordinateDeterminant
import RationalAbc.Elimination.MultislotCriterion
import RationalAbc.Elimination.TopCoordinateSupport
import RationalAbc.Elimination.LevelZeroStrict
import RationalAbc.Elimination.NegativeDigitFiltration
import RationalAbc.Elimination.GridVanishingTransport
import RationalAbc.Elimination.GridExtensionCore
import RationalAbc.Elimination.CoordinateRemoval
import RationalAbc.Elimination.LevelZeroInduction
import RationalAbc.Elimination.ClosedFieldElimination
import RationalAbc.Elimination.BaseFieldElimination
import RationalAbc.Elimination.EliminationData
import RationalAbc.Elimination.DeterminantPower
import RationalAbc.Elimination.ClosedSupportPower
import RationalAbc.Elimination.ParameterSpace
import RationalAbc.Elimination.ComplementField
import RationalAbc.Elimination.LeadingCoefficient
import RationalAbc.Elimination.Assembly
import RationalAbc.Lifts.HalfScaleDistance
import RationalAbc.Lifts.ScaleParameters
import RationalAbc.Lifts.EquivariantChoice
import RationalAbc.Lifts.ConeAlgebra
import RationalAbc.Lifts.ConvexBalls
import RationalAbc.Lifts.OrthogonalCones
import RationalAbc.Lifts.OppositePoints
import RationalAbc.Lifts.SumDefect
import RationalAbc.Lifts.CompareScales
import RationalAbc.Lifts.LogScaleBounds
import RationalAbc.Lifts.Projection
import RationalAbc.Lifts.Busemann
import RationalAbc.Lifts.TwoPointIdentities
import RationalAbc.Lifts.TailDistance
import RationalAbc.Lifts.PreOperator
import RationalAbc.Lifts.TestFamily
import RationalAbc.Lifts.ReferenceFamilyGood
import RationalAbc.Lifts.PrimeParameterBounds
import RationalAbc.Lifts.NumericalErrorFull
import RationalAbc.Lifts.SampleSelection
import RationalAbc.Lifts.CoordinateShear
import RationalAbc.Lifts.ShiftedBoxEstimate
import RationalAbc.Lifts.LineAndBoxInit
import RationalAbc.Lifts.PreScalingAndIter
import RationalAbc.Lifts.NormalizedAverageDistance
import RationalAbc.Lifts.NormalizedAverage
import RationalAbc.Lifts.RationalApproxStep
import RationalAbc.Lifts.ResidueCongruenceStep
import RationalAbc.Lifts.ModelComparison
import RationalAbc.UniformTransfer.Assembly
import RationalAbc.SingleExchange
import RationalAbc.ExchangeUniformity
import RationalAbc.RankShear
import RationalAbc.SelectionPredicates
import RationalAbc.ChosenTransfers
import RationalAbc.Weights.SevenSlots
import RationalAbc.ProjectiveExchange
import RationalAbc.LevelSegments
import RationalAbc.OffNodes
import RationalAbc.ExternalLevels
import RationalAbc.ProfileDirections
import RationalAbc.InterpolationTransfer
import RationalAbc.CenteredLimit
import RationalAbc.TripleApproximation
import RationalAbc.LocalEstimate.QuotientInterpolation
import RationalAbc.LocalEstimate.QuotientTransfer
import RationalAbc.DualSlice
import RationalAbc.ThresholdBase
import RationalAbc.FourPointLimit
import RationalAbc.PairLimit
import RationalAbc.PairApproximation
import RationalAbc.IntegralMoment
import RationalAbc.ProfileBase
import RationalAbc.ProfileField
import RationalAbc.FrobeniusScore
import RationalAbc.ScoreSeparation
import RationalAbc.NodeResponse
import RationalAbc.ThreeNodeResponse

/-!
# Rational abc and the logarithmic gap

Reading edition of project 11, P.M95433 lines 21–27 and P.M51623 lines 23–37.
The numerical cutoff is explicit. The first theorem isolates three
inputs. The second fixes the certificate predicate and reduces its
construction to elimination. The third restores the original vanishing
test and reduces the radical bound to second-stage membership.
The elimination assembly supplies the certificate and factorial grid.
The recursive grid proof leaves two estimates on the same local model.

The same inequality for large c yields two results. In the first, j depends
only on the requested exponent. In the second, j depends on c itself.
-/

namespace RationalAbcReading

/-- Both estimates use exactly the same function of j. -/
theorem abc_and_logGap_of_prime_selection (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 := by
  have above := logRadicalAbove_of_prime_selection V build deduce
    (heightEnvelope explicitGrowth) uniform
  exact ⟨abc_of_threshold_family _ above cutoff_bound,
    logGap_of_threshold_family _ above cutoff_bound⟩

-- Project 11 · P.M51623 · lines 23–37 · adapted
-- Supply the construction from P.M58921 with the proved auxiliary polynomial.
-- The arithmetic implication and uniform prime selection are still hypotheses.
theorem abc_and_logGap_of_elimination (V : PrimeVanishing)
    (eliminate : Certificates.Elimination)
    (deduce : LogBoundFromCertificate Certificates.homogeneousCertificate (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_prime_selection V (Certificates.certificate_from_balance eliminate)
    deduce uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Use the concrete vanishing test. The weighted point and the contradiction
-- at the selected prime reduce the radical bound to a membership statement.
theorem abc_and_logGap_of_second_stage
    (eliminate : Certificates.Elimination)
    (member : WeightedPoint.SecondStageMembership)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination WeightedPoint.terminalVanishing eliminate
    (WeightedPoint.radical_bound member) uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Combine the two membership stages with the weighted-point argument.
-- Elimination and the uniform prime-selection bound remain explicit.
theorem abc_and_logGap_of_elimination_and_selection
    (eliminate : Certificates.Elimination)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination WeightedPoint.terminalVanishing eliminate
    Membership.radical_bound_from_certificate uniform

-- Project 11 · P.M51623 · lines 25–30 · adapted
-- Isolate first-stage membership. Weight transfer (P.M65465) and the
-- second-stage reduction (P.M34862) supply the rest of the membership input.
theorem abc_and_logGap_of_first_stage
    (eliminate : Certificates.Elimination)
    (first : Membership.FirstStageMembership)
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_second_stage eliminate
    (Membership.second_stage_membership Membership.weight_transfer first) uniform

-- Project 11 · P.M12451 · lines 25–28 and P.M51623 · lines 25–30
-- Use both local estimates with the same length model. Pointwise transfer
-- supplies the last input to the uniform selection theorem.
theorem abc_and_logGap_of_grids_and_rules
    (eliminate : Certificates.Elimination)
    (D : Preliminary.LocalLengthModel) (lengths : Preliminary.LocalLengthEstimate D)
    (rules : Preliminary.RawRuleEstimate D explicitGrowth)
    (hRec : Preliminary.GridExtension Preliminary.recursiveGridBound)
    (hGrid : Preliminary.GridExtension Preliminary.factorialGridBound) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection eliminate
    (Preliminary.uniform_prime_selection_of_rules D lengths rules hRec hGrid
      UniformTransfer.pointwise_transfer_holds)

-- P.M85002:40 supplies the elimination input in the certificate construction.
theorem abc_and_logGap_of_selection
    (uniform : UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing)
      (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection Elimination.elimination uniform

-- The two projections of P.M85002 discharge different hypotheses.
-- Its first projection concerns the factorial grid only.
theorem abc_and_logGap_of_recursive_grid_and_rules
    (D : Preliminary.LocalLengthModel) (lengths : Preliminary.LocalLengthEstimate D)
    (rules : Preliminary.RawRuleEstimate D explicitGrowth)
    (hRec : Preliminary.GridExtension Preliminary.recursiveGridBound) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_grids_and_rules Elimination.elimination D lengths rules hRec
    Elimination.factorial_grid_extension

-- P.M81580 supplies the recursive grid. The two estimates must still
-- refer to the very same length functions.
theorem abc_and_logGap_of_local_estimates
    (D : Preliminary.LocalLengthModel) (lengths : Preliminary.LocalLengthEstimate D)
    (rules : Preliminary.RawRuleEstimate D explicitGrowth) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_recursive_grid_and_rules D lengths rules Preliminary.recursive_grid_extension_holds

-- P.M02305 supplies the lengths. The missing rule estimate must use the
-- same family of sampled witnesses, including their sampling hypotheses.
open LocalGeometry.PrimeGeometry.Estimates in
theorem abc_and_logGap_of_sampled_rules
    (rules : Preliminary.RawRuleEstimate sampledLengthModel explicitGrowth) :
    AbcInequality ∧ LogGap 12 78 :=
  abc_and_logGap_of_local_estimates sampledLengthModel sampled_length_estimate rules

end RationalAbcReading
