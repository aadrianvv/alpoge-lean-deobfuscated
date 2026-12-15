# Source coverage

The goal is a readable counterpart for **every Lean file** in the [14 source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), including helpers and build entry points. Scope is tracked per original path. A translation can cover several modules, and a long module can split into several lessons.

| Scope | Files | Lines |
| --- | ---: | ---: |
| All archived Lean source | 100,481 | 14,588,931 |
| Reachable from the 56 proof entry points | 100,327 | 14,577,554 |
| Outside those import trees | 154 | 11,377 |

There are **39,600 distinct file contents** by SHA-256. The [compressed inventory](data/source-files.tsv.gz) lists each project, module, archive, newline count, file digest and direct project imports. To locate a file and all its identical copies, run `python3 scripts/inventory.py --copies project-11 P.M06157` from the repository root. Use Python 3.11 or later. Recreate the index from local archives with `python3 scripts/inventory.py --rebuild ARCHIVE_DIR`. The script verifies the hashes before reading each archive.

## Two ways to read a proof

The [proof library](Edition/) retains the Lean proof text with reversible renamings, import edits, indentation adjustments and opening explanations. It shares a file across projects only when its imports agree all the way down. The [per-proof table](Edition/STATUS.md) tracks all 56 entry points. The [coverage bar](README.md) counts original paths that can be recovered from these drafts, including the unchanged statements.

The separate teaching translations below reorganize selected proofs around the mathematics. Their counts can overlap with the library. Never add the two totals.

## Teaching translations by source module

**587 whole-file translations** · **530 checked translations** · 57 drafts remaining

For each checked translation we build the Lean modules, compare every mapped declaration with the archive, audit the axioms and review the mathematical explanation. The [verification notes](VERIFICATION.md) describe the arguments and give replay commands.

The [56 entry files](EntryPoints/) connect the published targets to their imported results. Each [checked entry](EntryPoints/README.md#results) counts once, even when it shares imports with another proof. The following **531** project 11 files have translations for every declaration. This count excludes partial translations, generalized arguments and duplicates in other projects. A checked module may still prove a conditional result.

| Original module | Reading edition |
| --- | --- |
| P.M00169 | [Cardinalities and thresholds](RationalAbc/UniformTransfer.lean), [pointwise transfer](RationalAbc/UniformTransfer/Pointwise.lean#L120-L145), [assembly](RationalAbc/UniformTransfer/Assembly.lean#L26-L29) and [uniform selection](Integration/UniformSelection.lean#L36-L41) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M00188 | [Sampling on a uniform grid](RationalAbc/LocalEstimate/FiltrationBounds.lean) · [Checked](VERIFICATION.md#step-constraints-and-first-moments) |
| P.M00775 | [Assemble level-zero reduction, grid extension and elimination](RationalAbc/Elimination/Assembly.lean) · [Checked](VERIFICATION.md#assembly-of-grid-extension-and-elimination) |
| P.M01130 | [Determinant bounds through finite and infinite place norms](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M01175 | [Distance on a valued lattice](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M01257 | [The score gap and nonnegative maximizers](RationalAbc/ScoreBasis.lean) · [Checked](VERIFICATION.md#the-two-interpolation-degrees-and-the-best-score) |
| P.M01316 | [Expand one coordinate at a time](RationalAbc/LocalEstimate/SlotSeries.lean) · [Checked](VERIFICATION.md#power-series-of-upper-triangular-operators) |
| P.M01451 | [Counting leaves after expanding the rule tests](RationalAbc/SelectionLeaves.lean) · [Checked](VERIFICATION.md#rule-selection) |
| P.M01807 | [Signed combinations from nonnegative ones](RationalAbc/LocalEstimate/GaussianCombinations.lean) · [Checked](VERIFICATION.md#extending-gaussianity-beyond-the-positive-cone) |
| P.M02305 | [The local estimate at the auxiliary height](RationalAbc/LocalEstimate/LocalEstimateProof.lean) · [Checked](VERIFICATION.md#discharging-the-local-estimate-inputs) |
| P.M02479 | [Encoded points and factor polynomials](EffectiveRoth/PointWeights.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M02502 | [The distribution of the sum](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M02721 | [Admissible weights and tags in expanded tests](RationalAbc/SelectionBounds.lean) · [Checked](VERIFICATION.md#rule-selection) |
| P.M02727 | [The limit of a controlled sequence](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M02900 | [Evaluate the integer character](RationalAbc/LocalEstimate/ReversedEvaluation.lean) · [Checked](VERIFICATION.md#choosing-duality-and-lifting-together) |
| P.M03202 | [Support under power substitution](RationalAbc/Weights/Substitution.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M03347 | [Norm and height facts for unit sum forms](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M03434 | [Relative length](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M03765 | [Isometries, convex subsets and Hilbert spaces](RationalAbc/Lifts/GeodesicInequalities.lean) · [Checked](VERIFICATION.md#geodesic-inequalities-limits-and-isometries) |
| P.M03773 | [From a pairing to a degree](RationalAbc/LocalEstimate/FiltrationIndicators.lean) · [Checked](VERIFICATION.md#indicators-and-the-greatest-maximizing-step) |
| P.M03901 | [Prime selection](RationalAbc/WeightedPoint/Selection.lean) and [terminal contradiction](RationalAbc/WeightedPoint.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M04007 | [Proof of scale compatibility](RationalAbc/LocalEstimate/ScaleComparison.lean) · [Checked](VERIFICATION.md#matching-the-discrete-and-gaussian-scales) |
| P.M04207 | [Gaussian regression and threshold events](RationalAbc/LocalEstimate/GaussianRegression.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M04381 | [Unit form witness data and stage cutoffs](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M04806 | [Recover a homogeneous certificate over an algebraically closed field](RationalAbc/Elimination/ClosedFieldElimination.lean) · [Checked](VERIFICATION.md#coordinate-removal-and-elimination-over-the-base-field) |
| P.M04901 | [Vanishing and weight bounds under grid substitution](RationalAbc/Elimination/GridSubstitution.lean) · [Digit estimates](RationalAbc/Membership/Evaluation.lean) · [Difference bound](RationalAbc/Elimination/NegativeDigitFiltration.lean) · [Transport](RationalAbc/Elimination/GridVanishingTransport.lean) · [Checked](VERIFICATION.md#substitution-on-the-integer-grid) |
| P.M05519 | [Integral approximation bounds at archimedean places](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M05615 | [Homogenization in weighted degree](RationalAbc/UniformTransfer/Homogenization.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M05734 | [The Artin–Hasse congruence](RationalAbc/LocalEstimate/ArtinHasseCoefficients.lean) · [Checked](VERIFICATION.md#an-integral-witt-character) |
| P.M06157 | [Height estimates](RationalAbc/Height.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M06216 | [Linear maps via their graphs](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M06270 | [Polynomial weight filtrations and two-variable elimination](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M06486 | [Homogenization, coefficient recovery and degree bounds](MordellPlaneCurves/Arith/PolynomialHeights.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M06609 | [Truncation and discretization](RationalAbc/LocalEstimate/FiltrationOperations.lean) · [Checked](VERIFICATION.md#filtration-sums-and-changes-of-level) |
| P.M07083 | [Positive-input bounds from two-stage prime selection and a witness](EffectiveRoth/PrimeContradiction.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M07101 | [Testing the projection inequality](RationalAbc/Lifts/ConePairing.lean) · [Checked](VERIFICATION.md#cone-pairing-and-doubled-midpoints) |
| P.M07410 | [Discretizing the weights and keeping the factor margin](RationalAbc/Fixed/Choices.lean) · [Checked](VERIFICATION.md#discretization-and-admissibility) |
| P.M07586 | [Rank limits via graphs](RationalAbc/LocalEstimate/TraceLimits.lean) · [Checked](VERIFICATION.md#limits-of-block-systems-and-endomorphisms) |
| P.M07592 | [Keep the constant terms in a smaller parameter space](RationalAbc/Elimination/ParameterSpace.lean) · [Checked](VERIFICATION.md#constructing-the-leading-coefficient-relation) |
| P.M07678 | [Composed explicit bounds for subspace and archimedean cases](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M08104 | [Positivity of norms and tail height bounds](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M08252 | [Geodesic averages and rays](RationalAbc/Lifts/ConeDefinitions.lean) · [Checked](VERIFICATION.md#geodesics-rays-and-cone-operations) |
| P.M08623 | [Passing to a dense subset’s completion](RationalAbc/Lifts/GeodesicInequalities.lean) · [Checked](VERIFICATION.md#geodesic-inequalities-limits-and-isometries) |
| P.M08625 | [A scaled copy of a subspace of tuples](RationalAbc/LocalEstimate/GridRealization.lean) · [Checked](VERIFICATION.md#length-bounds-by-coordinate-selection) |
| P.M08834 | [Identifying a geodesic point](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M09344 | [Auxiliary parameters for the construction](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M09440 | [Transporting weights through evaluation](RationalAbc/Weights/Frame.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M09632 | [Removing the discriminant cutoff from the field count](ClassGroupsAndFields/RemoveCutoff.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M09709 | [Controlling barycenter displacement](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M09888 | [Building the weighted model from the norm denominator bound](MordellPlaneCurves/ModelAssembly.lean) · [Checked](VERIFICATION.md#planecurve-geometry) |
| P.M09895 | [Scales and slots](RationalAbc/PreliminaryBounds.lean) · [Stage tests](RationalAbc/PreliminarySelection.lean) · [Full grid](RationalAbc/Product/GridTransfers.lean) · [Expanded point](RationalAbc/Fixed/Data.lean) · [Embedding](RationalAbc/TerminalReduction.lean) · [Checked](VERIFICATION.md#stage-parameters-and-grid-tests) |
| P.M10111 | [Adding bounds under convolution](RationalAbc/LocalEstimate/RelativeGridBlocks.lean) · [Checked](VERIFICATION.md#constructing-the-coefficient-projections) |
| P.M10113 | [First-stage membership](RationalAbc/Membership/FirstStage.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M10391 | [Alternative elimination schedule](EffectiveRoth/AlternativeBounds.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M10590 | [Finite norm bounds and proximity nonnegativity](EffectiveSubspace/SubspaceFiltrationCore.lean), [additional proofs](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M10674 | [The radial ray limit](RationalAbc/Lifts/ConePairing.lean) · [Checked](VERIFICATION.md#cone-pairing-and-doubled-midpoints) |
| P.M10939 | [Descending a stable operator](RationalAbc/LocalEstimate/TraceOperators.lean) · [Checked](VERIFICATION.md#operators-on-a-measured-subquotient) |
| P.M10991 | [Carry polynomials for the second Witt coordinate](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M10993 | [Function-field genus and the cubic-exponent bound](MordellPlaneCurves/Basic.lean) · [Checked](VERIFICATION.md#planecurve-geometry) |
| P.M11173 | [Reduction to positive coprime inputs](EffectiveRoth/PositiveReduction.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M11322 | [Moments of the standard normal law](RationalAbc/GaussianHeight.lean) · [Checked](VERIFICATION.md#gaussian-estimates-for-rational-abc) |
| P.M11502 | [Approximation by finite ranges](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M11853 | [Eliminating formal witnesses](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M12098 | [Presenting the quotient model](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M12122 | [Harmonic estimate](RationalAbc/Harmonic.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M12917 | [Factor membership by Taylor expansion](RationalAbc/Membership/FactorMembership.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M13026 | [Algebraic dependence in a polynomial extension](RationalAbc/Elimination/PolynomialDependence.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M13230 | [Embedding and total weight](RationalAbc/ProductWeights.lean) · [Product construction](RationalAbc/ProductExtension.lean) · [Checked](VERIFICATION.md#induction-for-the-product) |
| P.M13441 | [Transfer to congruent integer points](RationalAbc/LocalEstimate/Transfer.lean) · [Checked](VERIFICATION.md#standalone-local-estimates) |
| P.M13501 | [A degree cutoff for the translated action](RationalAbc/LocalEstimate/VectorTranslations.lean) · [Checked](VERIFICATION.md#translating-vector-polynomials-on-a-finite-grid) |
| P.M13706 | [Small nonzero ideal elements at infinite places](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M13835 | [A Gaussian slab bound](RationalAbc/LocalEstimate/Slab.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M13836 | [Lift a slot polynomial into the grid](RationalAbc/LocalEstimate/SlotPolynomial.lean) · [Checked](VERIFICATION.md#slot-degrees-and-block-products) |
| P.M13979 | [Homogenized error and the Liouville bound](EffectiveRoth/Approximation.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M14023 | [Two-variable evaluation](RationalAbc/LocalEstimate/VectorTranslations.lean) · [Checked](VERIFICATION.md#translating-vector-polynomials-on-a-finite-grid) |
| P.M14463 | [Extracting a shifted coefficient](RationalAbc/LocalEstimate/ShiftedCharacter.lean) · [Checked](VERIFICATION.md#reversing-the-level-index) |
| P.M14468 | [Height estimates for the grid coordinates](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#fixedsystem-inputs) |
| P.M14500 | [Coordinate variables](RationalAbc/Weights/Frame.lean) and [Witt expansion and truncation](RationalAbc/Auxiliary/Calculus.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M14511 | [Pass an image bound to the limit](RationalAbc/LocalEstimate/SpectralCells.lean) · [Checked](VERIFICATION.md#fiber-cells-and-tests-on-closed-rays) |
| P.M14695 | [Concavity along geodesics](RationalAbc/Lifts/GeodesicEstimates.lean) · [Checked](VERIFICATION.md#ray-limits-boolean-cubes-and-mean-bounds) |
| P.M14822 | [Radicals bounded by the index divisors of the discriminant](ClassGroupsAndFields/MalleUpper.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M14996 | [Preliminary bounds](RationalAbc/UniformTransfer/InputBounds.lean) and [extended sizes](RationalAbc/UniformTransfer.lean#L73-L87) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M15191 | [A pair of independent interpolants with exact determinant](RationalAbc/OrderBasis.lean) · [Checked](VERIFICATION.md#the-two-interpolation-degrees-and-the-best-score) |
| P.M16142 | [The slab cost of a shifted threshold](RationalAbc/LocalEstimate/RelativeThresholds.lean) · [Checked](VERIFICATION.md#weights-and-thresholds-after-lifting) |
| P.M16174 | [Realizing the compatible order](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M16301 | [Superadditivity of the mixed moment](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M16428 | [Decoupled subspace bounds from alternative reductions](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M16536 | [Rigidity of equality in the CAT(0) inequality](RationalAbc/Lifts/FlatTriangle.lean) · [Checked](VERIFICATION.md#rigidity-and-orthogonal-products) |
| P.M16800 | [Approximation exponents and their sufficient conditions](EffectiveRoth/Exponents.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M16947 | [Integrated degrees on a grid](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M17137 | [Variables and polynomials for multi-unit elimination](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M17207 | [The final rank error fits inside the rule allowance](RationalAbc/SelectionErrors.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M17311 | [Derivatives of powers of an ideal](RationalAbc/Elimination/IdealPowerDerivative.lean) · [Checked](VERIFICATION.md#grid-reductions) |
| P.M17319 | [From a grid approximation to the lifted strip](RationalAbc/LocalEstimate/StripGrid.lean) · [Checked](VERIFICATION.md#lifting-the-gaussian-strip) |
| P.M17587 | [Shearing the two labels of a coordinate](RationalAbc/RankShear.lean) · [Checked](VERIFICATION.md#shearing-a-pair-of-labels) |
| P.M17602 | [Undoing a cone shift](RationalAbc/LocalEstimate/FiltrationIdentities.lean) · [Checked](VERIFICATION.md#cancellation-and-nonexpanding-maps) |
| P.M17682 | [Character factorization by induction](RationalAbc/LocalEstimate/CharacterFactorization.lean) · [Checked](VERIFICATION.md#separating-the-first-linear-coefficients) |
| P.M17711 | [Geometric and partition series bounds](EffectiveSubspace/SeriesBounds.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M17783 | [Minimization with quadratic growth](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M17840 | [A product over Witt coordinates](RationalAbc/LocalEstimate/WittCharacter.lean) · [Checked](VERIFICATION.md#an-integral-witt-character) |
| P.M18003 | [Restricting grid tests](RationalAbc/Product/GridTransfers.lean) and [applying the full-grid transfers](RationalAbc/ChosenTransfers.lean) · [Checked](VERIFICATION.md#restricting-transfers-to-selected-points) |
| P.M18636 | [Prefix spans, adelic lattices and embedded vectors](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M18701 | [Box preimage volume and covolume bounds](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M19065 | [Logarithmic sums over places and height bounds](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M19226 | [Saturation and independence of polynomial iterates](RationalAbc/Elimination/SaturatedIterateDeterminant.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M19347 | [Where associativity holds](RationalAbc/Lifts/ConePairing.lean) · [Checked](VERIFICATION.md#cone-pairing-and-doubled-midpoints) |
| P.M19375 | [Isometric translation by opposite points](RationalAbc/Lifts/OppositePoints.lean) · [Checked](VERIFICATION.md#opposite-points-and-box-translations) |
| P.M19394 | [Endomorphism algebra](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M19507 | [Criterion for exceptional gaps](EffectiveSubspace/BranchB1.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M19582 | [Dimension of a translated annihilator](RationalAbc/LocalEstimate/DualDimensions.lean) · [Checked](VERIFICATION.md#annihilators-and-the-dimension-test) |
| P.M19792 | [A uniform existential cutoff for interpolation](RationalAbc/RecursiveGrid/Rounding.lean) · [Checked](VERIFICATION.md#rounding-the-recursive-grid-weights) |
| P.M19940 | [Localize the lifted action](RationalAbc/LocalEstimate/GridBlocks.lean) · [Checked](VERIFICATION.md#the-induced-grid-and-its-action) |
| P.M19983 | [Computability of arithmetic operations on natural numbers](EffectiveRoth/Computability.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M20129 | [Monotonicity of the recursive grid bound](RationalAbc/PreliminaryBounds.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M20152 | [Degree bounds for staged multivariate specialization products](EffectiveSubspace/MultivariateSpecialization.lean) · [Checked](VERIFICATION.md#multivariate-specialization) |
| P.M20270 | [Supermodularity on upper sets](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M20280 | [Reducing a finite-dimensional subspace](RationalAbc/Elimination/SubspaceReduction.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M20347 | [Detecting the sum distribution](RationalAbc/LocalEstimate/FiltrationApproximation.lean) · [Checked](VERIFICATION.md#finite-approximations-and-addition) |
| P.M20350 | [Descent through the filtration](RationalAbc/UniformTransfer/Descent.lean) and [application](RationalAbc/UniformTransfer/Assembly.lean#L26-L29) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M20366 | [Differentiation and the product differential equation](MordellPlaneCurves/Arith/PolynomialHeights.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M20664 | [Slack, grid order and counting bounds](RationalAbc/PreliminaryBounds.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M20991 | [Equality after a map](RationalAbc/LocalEstimate/FiltrationOpposition.lean) · [Checked](VERIFICATION.md#opposition-images-and-cancellation) |
| P.M21141 | [The degree cost of a rational quotient](RationalAbc/OrderCost.lean) · [Checked](VERIFICATION.md#the-two-interpolation-degrees-and-the-best-score) |
| P.M21198 | [Exact gain intervals and the estimate outside Frobenius windows](RationalAbc/ThreeNodeResponse.lean) · [Checked](VERIFICATION.md#exceptional-scores-on-three-nodes) |
| P.M21204 | [Admissibility tests](EffectiveRoth/Basic.lean) and [their computability](EffectiveRoth/Computability.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M21307 | [Lifting a quotient back to its interval](RationalAbc/LocalEstimate/TraceInterval.lean) · [Checked](VERIFICATION.md#the-interval-model-of-a-subquotient) |
| P.M21381 | [Extended relations](RationalAbc/UniformTransfer/Relations.lean) and [factor values](RationalAbc/UniformTransfer/Pointwise.lean#L37-L43) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M21395 | [Errors in relative ranks and weighted sums](RationalAbc/SelectionErrors.lean) · [Checked](VERIFICATION.md#errors-in-relative-ranks) |
| P.M21505 | [The regular representation on strict weight sublevels](RationalAbc/Elimination/StrictRegularRepresentation.lean) and [convolution](RationalAbc/Elimination/WittRepresentationConvolution.lean) · [Checked](VERIFICATION.md#from-finite-derivative-families-to-a-prime-shift) |
| P.M21694 | [Iterate removal down to level zero](RationalAbc/Elimination/LevelZeroInduction.lean) · [Checked](VERIFICATION.md#coordinate-removal-and-elimination-over-the-base-field) |
| P.M21713 | [Place scale divisors and rescaling bounds](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M21827 | [Power substitutions on monomials](RationalAbc/Certificates/Lift.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M21864 | [A common width for all cell grids](RationalAbc/LocalEstimate/ForwardGrid.lean) · [Checked](VERIFICATION.md#the-uniform-forward-grid-lift) |
| P.M22911 | [Costs over prime factors](RationalAbc/LocalEstimate/PrimeCosts.lean) · [Checked](VERIFICATION.md#summing-costs-over-the-prime-divisors) |
| P.M23269 | [Field counts with explicit constants](ClassGroupsAndFields/Basic.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M23324 | [Truncated power identity for Witt vectors](EffectiveSubspace/Reduction.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M23357 | [Operator lift existence](RationalAbc/LocalEstimate/OperatorLiftExistence.lean) · [Checked](VERIFICATION.md#existence-of-the-operator-lift) |
| P.M23878 | [Counting primes by a central binomial coefficient](RationalAbc/PrimeWindow.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M23981 | [Place product and logarithmic factorial estimates](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M24328 | [Reduction to unit sums via linear forms](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M25147 | [Coupling an additional filtration to L²](RationalAbc/LocalEstimate/CellFiltrations.lean) · [Checked](VERIFICATION.md#from-measurable-cells-to-joint-laws) |
| P.M25686 | [Multiply operators on different slots](RationalAbc/LocalEstimate/SlotProducts.lean) · [Checked](VERIFICATION.md#ordered-products-and-oneslot-errors) |
| P.M26432 | [Approximating with prescribed steps](RationalAbc/LocalEstimate/FiltrationApproximation.lean) · [Checked](VERIFICATION.md#finite-approximations-and-addition) |
| P.M26744 | [Bidegrees of Witt monomials](RationalAbc/Certificates/Bidegree.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M26910 | [Finite place ideal bounds and frame parameter inequalities](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M26972 | [Lift a homogeneous form at level zero](RationalAbc/Elimination/HomogeneousLiftLevelZero.lean) · [Checked](VERIFICATION.md#eliminating-levels) |
| P.M27586 | [Existence of constant-speed geodesics](RationalAbc/Lifts/MetricCone.lean) · [Checked](VERIFICATION.md#metric-ingredients-for-the-lift-estimates) |
| P.M28370 | [One coordinate shift](RationalAbc/LocalEstimate/RelativeCoordinate.lean) · [Checked](VERIFICATION.md#endomorphisms-and-the-kernel-of-a-box-shift) |
| P.M28515 | [Isometries on a cone](RationalAbc/LocalEstimate/ConeEmbedding.lean) · [Checked](VERIFICATION.md#two-inputs-for-the-l-representation) |
| P.M28573 | [Transferring powers of lifted factors](RationalAbc/Transfers/Factor.lean) · [Checked](VERIFICATION.md#powers-of-a-lifted-factor) |
| P.M28689 | [Remove a highest coordinate by a determinant](RationalAbc/Elimination/TopCoordinateDeterminant.lean) · [Derivative ideal](RationalAbc/Certificates/Ideal.lean) · [Checked](VERIFICATION.md#removing-a-top-coordinate-by-a-determinant) |
| P.M28830 | [Normalized filtered volume from unit form results](EffectiveSubspace/SubspaceBranchA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M29167 | [Dehomogenization of squarefree binary forms](EffectiveRoth/Dehomogenize.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M29253 | [Place norm products and volume filtered excess reduction](EffectiveSubspace/SubspaceBranchA.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M29268 | [Completeness of a finite product](RationalAbc/LocalEstimate/TraceLimits.lean) · [Checked](VERIFICATION.md#limits-of-block-systems-and-endomorphisms) |
| P.M29515 | [The derivative ideal and its weight components](RationalAbc/Certificates/Ideal.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M29764 | [Partial derivatives of weighted homogeneous polynomials](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M29792 | [Auxiliary polynomial](RationalAbc/Auxiliary.lean) and [certificate family](RationalAbc/Certificates.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M29834 | [Tail criteria](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M29940 | [Deterministic and averaged errors](RationalAbc/Lifts/GeodesicEstimates.lean) · [Checked](VERIFICATION.md#ray-limits-boolean-cubes-and-mean-bounds) |
| P.M30009 | [Kernel from the low and high images](RationalAbc/LocalEstimate/DualCoefficients.lean) · [Checked](VERIFICATION.md#annihilators-and-the-dimension-test) |
| P.M30137 | [Homogeneous Sylvester determinants and nonzero resultants](EffectiveRoth/Resultant.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M30141 | [Statements of reduction steps and auxiliary bounds](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M30217 | [Coupling with one extra filtration](RationalAbc/LocalEstimate/GaussianCouplings.lean) · [Checked](VERIFICATION.md#gaussian-projections-of-a-joint-cell-measure) |
| P.M30284 | [From common vanishing to a translated span](RationalAbc/LocalEstimate/TranslatedSpan.lean) · [Checked](VERIFICATION.md#standalone-local-estimates) |
| P.M30612 | [Basic properties of norms and heights](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M30838 | [Extract an irreducible factor](RationalAbc/Elimination/IrreducibleFactor.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M31342 | [Unique remainders for weighted monic generators](RationalAbc/Elimination/BoxRemainder.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M31575 | [Subquotients and morphisms](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M31633 | [Applying a matrix column by column](RationalAbc/LocalEstimate/TraceProducts.lean) · [Checked](VERIFICATION.md#relative-length-and-products) |
| P.M31764 | [From a Gaussian approximation to a graded grid](RationalAbc/LocalEstimate/GaussianGridLifts.lean) · [Checked](VERIFICATION.md#the-two-directions-of-grid-approximation) |
| P.M32309 | [Product density and truncation of Gaussian pairs](RationalAbc/LocalEstimate/Density.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M32697 | [When blocks preserve the selected grid space](RationalAbc/LocalEstimate/GridRealization.lean) · [Checked](VERIFICATION.md#length-bounds-by-coordinate-selection) |
| P.M32817 | [Grid projections, tensor subspaces and quotient operators](RationalAbc/LocalEstimate/GridTensor.lean) · [Checked](VERIFICATION.md#from-grid-projections-to-tensor-subspaces) |
| P.M33011 | [Weight-bounded forms and null filtration chains](EffectiveSubspace/MultivariateSpecialization.lean) · [Checked](VERIFICATION.md#multivariate-specialization) |
| P.M33124 | [Admissible parameters for the binary witness](EffectiveRoth/WitnessParameters.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M33131 | [Budget estimates](RationalAbc/Product/Budget.lean) · [Loss rate](RationalAbc/Terminal/Upper.lean) · [Slot depth](RationalAbc/Transfers/Centered.lean) · [Checked](VERIFICATION.md#products-and-powers) |
| P.M33397 | [Which tuples survive truncation?](RationalAbc/LocalEstimate/GridCoefficients.lean) · [Checked](VERIFICATION.md#polynomial-translation-in-a-finite-box) |
| P.M34018 | [Limiting gain, selected directions and response estimates](RationalAbc/ScoreSelection.lean) · [Checked](VERIFICATION.md#the-normalized-score-and-the-selected-map) |
| P.M34782 | [Controlling the correction in an ordered product](RationalAbc/LocalEstimate/RelativeProjectionFactors.lean) · [Checked](VERIFICATION.md#constructing-the-coefficient-projections) |
| P.M34862 | [Second-stage membership](RationalAbc/Membership/SecondStage.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M35010 | [Simultaneous quotient representatives](RationalAbc/LocalEstimate/QuotientRepresentatives.lean) · [Checked](VERIFICATION.md#operators-on-a-measured-subquotient) |
| P.M35199 | [Recursive grid bound](RationalAbc/PreliminaryBounds.lean), [selection input](RationalAbc/UniformTransfer/ExtendedSystem.lean), [terminal test](RationalAbc/SelectionPredicates.lean) and [constraints](RationalAbc/LocalEstimate/Constraints.lean) · [Checked](VERIFICATION.md#selection-predicates) |
| P.M35500 | [Nonnegative height](RationalAbc/PrimeSelection.lean) · [Evaluation bound](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#evaluation-and-nonvanishing) |
| P.M35618 | [Parameter bounds for lifting a stage](RationalAbc/UniformTransfer/CertificateParameters.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M35661 | [Weight filtrations on the extended coordinates](RationalAbc/UniformTransfer/WeightFiltrations.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M35664 | [Harmonic balance for the certificate family](RationalAbc/Weights/CertificateScale.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M36161 | [Entropy of Gaussian tails](RationalAbc/GaussianHeight.lean) · [Checked](VERIFICATION.md#gaussian-estimates-for-rational-abc) |
| P.M36259 | [Commute a slot slice with translation](RationalAbc/Elimination/SlotSlice.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M36453 | [Witt coordinate polynomials](Integration/WittCoordinates.lean), [seven slots](RationalAbc/Weights/SevenSlots.lean) and [standalone comparisons](data/abc-coordinates.tsv) · [Checked](VERIFICATION.md#witt-coordinates) |
| P.M36572 | [Translate on the complementary coordinates](RationalAbc/Elimination/ComplementTranslation.lean) · [Checked](VERIFICATION.md#translation-on-the-complement) |
| P.M36846 | [Bounded-degree coefficients in homogeneous ideal membership](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M37136 | [Bounding the weight of a box remainder](RationalAbc/Elimination/WeightedRemainder.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M38082 | [Choosing a nonvanishing shear direction](EffectiveRoth/ShearChoice.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M38138 | [Weighted residue steps and the constraint envelope](RationalAbc/LocalEstimate/ResidueEvaluation.lean) · [Checked](VERIFICATION.md#from-residue-labels-to-constraint-words) |
| P.M38660 | [Inner and shifted Gaussian boxes](RationalAbc/LocalEstimate/Boxes.lean) · [Checked](VERIFICATION.md#standalone-local-estimates) |
| P.M39043 | [Unit form product polynomials and elimination equations](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M39137 | [Closure under transformations](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M39259 | [First moment on an interval](RationalAbc/LocalEstimate/FiltrationOpposition.lean) · [Checked](VERIFICATION.md#opposition-images-and-cancellation) |
| P.M39741 | [Lifting a stage of the null filtration](RationalAbc/UniformTransfer/StageLift.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M39748 | [Metric product of orthogonal cones](RationalAbc/Lifts/OrthogonalCones.lean) · [Checked](VERIFICATION.md#rigidity-and-orthogonal-products) |
| P.M39887 | [Recovering the parameter sum](RationalAbc/LocalEstimate/CharacterProduct.lean) · [Checked](VERIFICATION.md#separating-the-first-linear-coefficients) |
| P.M39986 | [Character values by polynomial evaluation](RationalAbc/LocalEstimate/CharacterValues.lean) · [Checked](VERIFICATION.md#removing-a-frobenius-factor) |
| P.M39999 | [Eliminate one variable from a polynomial pair](RationalAbc/Elimination/EliminateVariable.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M40343 | [Admissibility of the expanded data](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#discretization-and-admissibility) |
| P.M40701 | [Homogenization bounds](EffectiveRoth/Homogenize.lean) and [the square-root exponent](EffectiveRoth/AlternativeBounds.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M41035 | [Weights under substitution](RationalAbc/Membership/SubstitutionWeights.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M41134 | [Witt families for minors and two-slot coefficients](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M41196 | [Logarithmic subspace, unit sum and proximity bounds](EffectiveSubspace/Basic.lean), [additional proofs](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M41242 | [Named constants used in the main bounds](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M41683 | [Frobenius descent](RationalAbc/LocalEstimate/FrobeniusDescent.lean) · [Checked](VERIFICATION.md#removing-a-frobenius-factor) |
| P.M41697 | [Stage predicates](RationalAbc/WeightedPoint/StagePredicates.lean) and [integration](Integration/Predicates.lean) · [Checked](VERIFICATION.md#stage-predicates) |
| P.M41859 | [Discriminant facts stated as propositions](ClassGroupsAndFields/Basic.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M42112 | [Single-coordinate Witt evaluation and prime shifts](RationalAbc/Elimination/SingleCoordinateWitt.lean) · [Checked](VERIFICATION.md#integer-coefficients-and-onecoordinate-witt-families) |
| P.M42264 | [Commutation on degree spans](RationalAbc/LocalEstimate/PointedCoefficients.lean) · [Checked](VERIFICATION.md#shift-operators-for-the-pointed-lift) |
| P.M42316 | [Two decompositions of a binary form](RationalAbc/Membership/BinaryForms.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M42359 | [Powers of weight spaces and the null filtration](RationalAbc/Product/Powers.lean) · [Checked](VERIFICATION.md#products-and-powers) |
| P.M42423 | [Unit form systems, witnesses and parameter bounds](EffectiveSubspace/SubspaceBranchA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M42692 | [Vanishing in three frames](RationalAbc/Auxiliary/Vanishing.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M42929 | [Partition series and power series reduction statements](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M42982 | [Factorization into distinct linear forms over Witt vectors](EffectiveRoth/WittFactorization.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M43231 | [Finding a stage that witnesses nonvanishing](RationalAbc/TerminalReduction.lean) · [Checked](VERIFICATION.md#evaluation-and-nonvanishing) |
| P.M43350 | [The product of coordinate shifts](RationalAbc/LocalEstimate/RelativeBox.lean) · [Checked](VERIFICATION.md#endomorphisms-and-the-kernel-of-a-box-shift) |
| P.M43398 | [General position proximity from subspace logarithms](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M43550 | [Gram kernel on individual levels](RationalAbc/LocalEstimate/GaussianData.lean) · [Checked](VERIFICATION.md#pairing-onelevel-residue-selectors) |
| P.M43837 | [Integral embeddings, lattice bases and local congruences](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M44118 | [Witt evaluation](RationalAbc/Auxiliary/Calculus.lean), [composition](RationalAbc/Certificates/Derivative.lean), [translation](RationalAbc/LocalEstimate/Translation.lean) and [ordinary partial derivatives](RationalAbc/Elimination/FirstDerivativeOriginal.lean) · [Checked](VERIFICATION.md#witt-polynomial-calculus) |
| P.M44334 | [Preserve downward-closed support](RationalAbc/Elimination/ClosedSupportDerivative.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M44363 | [Square threshold](RationalAbc/SelectionPredicates.lean), [admissible data](RationalAbc/PreliminaryRules.lean) and [preliminary selection](RationalAbc/UniformTransfer.lean) · [Checked](VERIFICATION.md#selection-predicates) |
| P.M44472 | [Weighted power sums and shifted frame polynomials](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#loss-of-weight-under-differentiation) |
| P.M44549 | [Product and rescaled geodesics](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M44585 | [Opposite filtrations and cancellation](RationalAbc/LocalEstimate/FiltrationCone.lean) · [Checked](VERIFICATION.md#the-cone-of-realindexed-filtrations) |
| P.M44698 | [Hadamard space and its midpoint inequality](RationalAbc/Lifts/MetricCone.lean) · [Checked](VERIFICATION.md#metric-ingredients-for-the-lift-estimates) |
| P.M44798 | [Indices and size](RationalAbc/UniformTransfer.lean#L54-L60) and [the extended system](RationalAbc/UniformTransfer/ExtendedSystem.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M44981 | [Weighted homogeneous filtrations and Witt variable weights](EffectiveSubspace/WittAuxiliary.lean) · [Checked](VERIFICATION.md#witt-polynomial-reductions) |
| P.M45235 | [Computability of the binary logarithm and Roth cutoffs](EffectiveRoth/Computability.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M45432 | [Length bounds for a lift](RationalAbc/LocalEstimate/LiftLength.lean), [concrete lift](RationalAbc/LocalEstimate/GeometryLifts.lean) and [original input](Integration/LowWeightProjection.lean) · [Checked](VERIFICATION.md#concrete-lift-estimates) |
| P.M45749 | [Elimination variables, scaled coordinates and minor polynomials](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M46146 | [Dominated additive functions and moment bounds](RationalAbc/LocalEstimate/MomentBounds.lean) · [Checked](VERIFICATION.md#two-inputs-for-the-l-representation) |
| P.M46574 | [Homogenized products of substituted relations](RationalAbc/UniformTransfer/RelationProducts.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M46662 | [Determinant bounds, compound adjugates and signed maximal minors](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M46933 | [Minkowski bounds and integer approximation at real places](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M47247 | [Heights, norms and statements of subspace bounds](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M47387 | [Closed step constraints](RationalAbc/LocalEstimate/FiltrationBounds.lean) · [Checked](VERIFICATION.md#step-constraints-and-first-moments) |
| P.M47634 | [The reductions between field counts](ClassGroupsAndFields/Basic.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M47759 | [Coordinate selection](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M48127 | [Changing levels](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M48219 | [Division up to a strict weight cutoff](RationalAbc/LocalEstimate/Division.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M48633 | [Weights under a Witt matrix](RationalAbc/Weights/Frame.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M49428 | [Contraction under a common join or meet](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M49463 | [Group the floor masses by integer](RationalAbc/LocalEstimate/FiltrationCuts.lean) · [Checked](VERIFICATION.md#strict-complementary-cuts-and-floor-moments) |
| P.M49636 | [Choosing the measure and its first marginal](RationalAbc/LocalEstimate/FiltrationMeasures.lean) · [Checked](VERIFICATION.md#the-joint-measure-of-two-filtrations) |
| P.M50206 | [Variation under joins and meets](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M50334 | [Excess sums and place rescaling reductions](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M50574 | [Scaling the polar pairing](RationalAbc/Lifts/ConePairing.lean) · [Checked](VERIFICATION.md#cone-pairing-and-doubled-midpoints) |
| P.M50657 | [Fields with a fixed discriminant](ClassGroupsAndFields/FixedDiscriminant.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M50915 | [Separation and truncation at the local scale](RationalAbc/LocalEstimate/Scale.lean) · [Checked](VERIFICATION.md#standalone-local-estimates) |
| P.M50951 | [Complementary images](RationalAbc/LocalEstimate/RelativeImages.lean) · [Checked](VERIFICATION.md#endomorphisms-and-the-kernel-of-a-box-shift) |
| P.M51259 | [Witt truncation and a finite inverse series](RationalAbc/UniformTransfer/SubstitutionDescent.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M51352 | [Relative lengths of stacks](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M51462 | [Witt variable degree bounds and weight filtrations](EffectiveSubspace/WittAuxiliary.lean) · [Checked](VERIFICATION.md#witt-polynomial-reductions) |
| P.M51584 | [Embedded number fields and the qualitative counts](ClassGroupsAndFields/Basic.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M51821 | [Matrix entry sizes and orthogonal vector bounds](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M51868 | [Sylvester rank and degree of the gcd](MordellPlaneCurves/Arith/PolynomialHeights.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M51915 | [Degrees and support after the Witt substitution](RationalAbc/UniformTransfer/SubstitutionDegrees.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M52006 | [From Boolean elements to measurable sets](RationalAbc/LocalEstimate/JointCells.lean) · [Checked](VERIFICATION.md#boolean-cells-and-l-coordinates) |
| P.M52152 | [Factorial bounds and successive minima product](EffectiveSubspace/BranchB1.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M52415 | [Admissible subspaces](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M52899 | [House norms of integers and polynomials](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M53107 | [Minor determinant degree bounds and adjugate solutions](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M53202 | [Transferring a polynomial to a coordinate copy](RationalAbc/Transfers/Copy.lean) · [Checked](VERIFICATION.md#expansion-at-a-coordinate-copy) |
| P.M53227 | [Weighted point from a small radical](RationalAbc/WeightedPoint/PointWeights.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M53316 | [Projection and barycenter choices](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M53332 | [Density and completeness](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M53338 | [Nonzero values in general position](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M53441 | [Conjugated first derivatives and their powers](RationalAbc/Elimination/ConjugatedCoordinateOperator.lean) and [preceding coordinate](RationalAbc/Elimination/PrecedingDerivativePower.lean) · [Checked](VERIFICATION.md#removing-a-top-coordinate-by-a-determinant) |
| P.M53904 | [Frame conditions](RationalAbc/Weights/Coordinates.lean), [vanishing](RationalAbc/Auxiliary/Basic.lean), [family parameters](RationalAbc/Certificates/Family.lean) and [assembly](RationalAbc/Certificates.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M54024 | [Normalized scores and stabilization for arbitrary weights](RationalAbc/ScoreLimit.lean) · [Checked](VERIFICATION.md#the-normalized-score-and-the-selected-map) |
| P.M54084 | [Specifications for rounding, ideal elements and height bounds](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M54279 | [The quotient by zero relative length](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M54727 | [Splitting along measurable cells](RationalAbc/LocalEstimate/CellProjectors.lean) · [Checked](VERIFICATION.md#measurable-cells-and-grid-blocks) |
| P.M54777 | [Meets of two decreasing families](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M55106 | [An irreducible polynomial has a nonzero Witt derivative](RationalAbc/Elimination/LevelZeroStrict.lean) · [Frobenius root](RationalAbc/Elimination/FrobeniusObstruction.lean) · [Checked](VERIFICATION.md#eliminating-levels) |
| P.M55144 | [Core bound for the subspace theorem](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M55470 | [Tracing cells to a grid](RationalAbc/LocalEstimate/TraceCells.lean) · [Checked](VERIFICATION.md#measurable-cells-and-grid-blocks) |
| P.M55483 | [Certificates at dyadic depths](RationalAbc/Certificates/Family.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M55705 | [Reducing powers of a polynomial ideal](RationalAbc/Elimination/IdealPowerReduction.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M56208 | [Unit sum heights from logarithmic bounds](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M56317 | [Universal Witt evaluation and ideal membership transfer](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M56375 | [The joint L² isometry](RationalAbc/LocalEstimate/JointCells.lean) · [Checked](VERIFICATION.md#boolean-cells-and-l-coordinates) |
| P.M56427 | [Finite systems of equations](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M56484 | [Dual constraint spaces](RationalAbc/LocalEstimate/ConstraintSpaces.lean) and [integration](Integration/Vanishing.lean) · [Checked](VERIFICATION.md#constraint-spaces-and-prime-selection) |
| P.M56745 | [Weighted counting and Chernoff tail estimates](EffectiveSubspace/SeriesBounds.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M56978 | [Representatives of the expanded point](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#fixedsystem-inputs) |
| P.M57201 | [Clearing differential poles from local expansions](MordellPlaneCurves/PoleClearing.lean) · [Checked](VERIFICATION.md#planecurve-geometry) |
| P.M57609 | [Assembling the local estimate](RationalAbc/LocalEstimate/EstimateAssembly.lean) · [Checked](VERIFICATION.md#the-local-estimate-as-a-theorem-with-24-inputs) |
| P.M58460 | [Extend the grid criterion to every dimension](RationalAbc/Elimination/MultislotCriterion.lean) · [Checked](VERIFICATION.md#grid-reductions) |
| P.M58480 | [Size bound](RationalAbc/Size.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M58491 | [Expanded numerators and denominator exponents](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#fixedsystem-inputs) |
| P.M58567 | [Summing field counts over discriminants](ClassGroupsAndFields/NearlyLinear.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M58648 | [Comparing cube diagonals and edges](RationalAbc/Lifts/GeodesicEstimates.lean) · [Checked](VERIFICATION.md#ray-limits-boolean-cubes-and-mean-bounds) |
| P.M58663 | [Range and cardinality of the prescribed sizes](RationalAbc/RuleSizes.lean) · [Checked](VERIFICATION.md#rule-selection) |
| P.M58921 | [Certificate construction](RationalAbc/Certificates/Construction.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M59107 | [Flatness of the Gaussian density and a uniform lower bound for box mass](RationalAbc/LocalEstimate/FlatBoxes.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M59357 | [Admissibility](RationalAbc/Parameters.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M59360 | [Strict increase of the level moment](RationalAbc/LocalEstimate/WeightSupports.lean) · [Checked](VERIFICATION.md#slot-weights-and-the-strict-moment-increase) |
| P.M59446 | [Carry terms in Witt addition](RationalAbc/Elimination/ClosedSupportDerivative.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M59505 | [Constructing and restricting filtrations](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M59922 | [Size and loss bounds for a fixed system](RationalAbc/Fixed/Data.lean) · [Checked](VERIFICATION.md#fixedsystem-inputs) |
| P.M60500 | [Geometric sums in independent coordinates](RationalAbc/Weights/Geometric.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M60512 | [The distance as a second moment](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M60514 | [Maximizers and Frobenius expansion](RationalAbc/ScoreExpansion.lean) · [Checked](VERIFICATION.md#the-normalized-score-and-the-selected-map) |
| P.M60539 | [Splitting a projection](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M60705 | [Five scale compatibility laws](RationalAbc/LocalEstimate/ScaleCompatibility.lean) · [Checked](VERIFICATION.md#matching-the-discrete-and-gaussian-scales) |
| P.M61187 | [One sequence for every target ring](RationalAbc/LocalEstimate/WittCharacter.lean) · [Checked](VERIFICATION.md#an-integral-witt-character) |
| P.M61223 | [Constructing the four fields](RationalAbc/LocalEstimate/CharacterLift.lean) · [Checked](VERIFICATION.md#existence-of-the-operator-lift) |
| P.M62161 | [Lattice order bounds for the box and the rule target](RationalAbc/SelectionOrder.lean) · [Checked](VERIFICATION.md#rule-selection) |
| P.M62172 | [Multiplicative coefficients and the adjacent prime shift](RationalAbc/Elimination/WittRepresentationPrimeShift.lean) · [Character coefficients](RationalAbc/Elimination/WittCharacterCoefficients.lean) · [Powers](RationalAbc/Elimination/DerivativePowerSlotSpan.lean) · [Checked](VERIFICATION.md#from-finite-derivative-families-to-a-prime-shift) |
| P.M62246 | [The metric quotient](RationalAbc/LocalEstimate/LatticeUltraproduct.lean) · [Checked](VERIFICATION.md#ultraproducts-for-lattice-distance) |
| P.M62496 | [Four conditions on a Witt operator lift](RationalAbc/LocalEstimate/WittLiftData.lean) · [Checked](VERIFICATION.md#witt-operator-lift-data) |
| P.M62557 | [Vanishing on a one-slot grid](RationalAbc/Elimination/OneSlotGrid.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M63074 | [Descend the certificate to the base field](RationalAbc/Elimination/BaseFieldElimination.lean) · [Checked](VERIFICATION.md#coordinate-removal-and-elimination-over-the-base-field) |
| P.M63154 | [Submodule transport](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M63685 | [Discriminant bounds and bounded monomial spans](EffectiveSubspace/BranchB1.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M63695 | [Factorization by prime exponents](RationalAbc/Factorization.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M64211 | [Averaging the finite orbit](RationalAbc/Lifts/GeodesicOrbits.lean) · [Checked](VERIFICATION.md#invariant-centers-and-averages-over-finite-orbits) |
| P.M64306 | [The Malle-type count from the unramified count](ClassGroupsAndFields/MalleUpper.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M64333 | [Opposite superlevels give an L² representative](RationalAbc/LocalEstimate/JointCells.lean) · [Checked](VERIFICATION.md#boolean-cells-and-l-coordinates) |
| P.M64343 | [A signed threshold integral](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M64368 | [Transport the block action](RationalAbc/LocalEstimate/SlotMotion.lean) · [Checked](VERIFICATION.md#from-uniform-motion-to-the-oneslot-approximation) |
| P.M64373 | [Matrix actions](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M64412 | [Weighted polynomial scores on the projective line](RationalAbc/ProjectiveScore.lean) · [Checked](VERIFICATION.md#the-polynomial-score-on-the-projective-line) |
| P.M64674 | [Overhead for general position proximity reduction](EffectiveSubspace/SubspaceSeparation.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M64846 | [Local orders and bounds for constant-weight scores](RationalAbc/ProjectiveScoreBounds.lean) · [Checked](VERIFICATION.md#the-polynomial-score-on-the-projective-line) |
| P.M64897 | [Isolating a coordinate and tracking exact weights](RationalAbc/Elimination/UnivariateCoordinate.lean) · [Checked](VERIFICATION.md#removing-a-top-coordinate-by-a-determinant) |
| P.M65112 | [Wronskian bounds for projective agreement orders](RationalAbc/ScoreWronskian.lean) · [Checked](VERIFICATION.md#exceptional-scores-on-three-nodes) |
| P.M65151 | [Volume-filtered excess bounds and reductions](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M65210 | [Grid extension](RationalAbc/PreliminarySelection.lean) · [Transfers](RationalAbc/Product/GridTransfers.lean) · [Choices](RationalAbc/Fixed/Choices.lean) · [Stage conditions](RationalAbc/Fixed/WellFormed.lean) · [Admissibility](RationalAbc/Fixed/Data.lean) · [Product](RationalAbc/TerminalReduction.lean) · [Cutoff](RationalAbc/ProductCutoff.lean) · [Reduction](RationalAbc/ProductExtension.lean) · [Checked](VERIFICATION.md#chosengrid-definitions) |
| P.M65297 | [Admissible exponents for the extended point](RationalAbc/UniformTransfer/PointAdmissible.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M65367 | [The slot weights are at most one](RationalAbc/Fixed/WellFormed.lean) · [Checked](VERIFICATION.md#fixedsystem-inputs) |
| P.M65465 | [Transfer of weights](RationalAbc/Membership/WeightTransfer.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M65838 | [The area between the levels](RationalAbc/LocalEstimate/FiltrationApproximation.lean) · [Checked](VERIFICATION.md#finite-approximations-and-addition) |
| P.M65920 | [Expanding powers of sums of submodules](RationalAbc/Product/Powers.lean) · [Checked](VERIFICATION.md#products-and-powers) |
| P.M66031 | [Positive finite place norms and filtration products](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M66244 | [A nonzero polynomial with prescribed support](RationalAbc/Weights/Support.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M66337 | [Counting lattice points in a weighted simplex](RationalAbc/Elimination/WeightedSimplexCount.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M66584 | [Splitting a lattice element](RationalAbc/LocalEstimate/FiltrationOpposition.lean) · [Checked](VERIFICATION.md#opposition-images-and-cancellation) |
| P.M66599 | [Product coordinates and the symmetric sampling box](RationalAbc/SampleBox.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M67256 | [Cross terms in a product](RationalAbc/LocalEstimate/WeightSupports.lean) · [Checked](VERIFICATION.md#slot-weights-and-the-strict-moment-increase) |
| P.M67371 | [Lifting factor powers by Frobenius](RationalAbc/UniformTransfer/FrobeniusLifts.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M67705 | [Thresholds](RationalAbc/PreliminarySelection.lean) · [Threshold bounds](RationalAbc/Fixed/WellFormed.lean) · [Grid tests](RationalAbc/Terminal/Grid.lean) · [Rule lengths](RationalAbc/Terminal/Upper.lean) · [Checked](VERIFICATION.md#a-strict-upper-bound-for-rule-lengths) |
| P.M67763 | [Isometric translation of a pair by a box sum](RationalAbc/Lifts/BoxTranslation.lean) · [Checked](VERIFICATION.md#rigidity-and-orthogonal-products) |
| P.M68011 | [Dense extension by ultralimits](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M68349 | [Divisibility after differentiation](RationalAbc/Auxiliary/Derivative.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M68411 | [Quadratic moments and dense midpoints](RationalAbc/LocalEstimate/FiltrationCone.lean) · [Checked](VERIFICATION.md#the-cone-of-realindexed-filtrations) |
| P.M68730 | [Lower comparison from surviving mass](RationalAbc/LocalEstimate/RelativeLower.lean) · [Checked](VERIFICATION.md#comparing-relative-lengths-through-the-gaussian-grid) |
| P.M69338 | [Substitution and weighted degree on Witt coordinates](RationalAbc/UniformTransfer/Descent.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M69435 | [Descending vanishing after substitution](RationalAbc/UniformTransfer/SubstitutionDescent.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M69746 | [Coordinate changes and the coefficient norm](EffectiveRoth/CoordChange.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M70091 | [Computability of composed subspace and archimedean bounds](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M70114 | [Exponential tail for the degree](RationalAbc/Weights/Tail.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M70215 | [Finding enough primes after removing the bad sets](RationalAbc/PrimeWindow.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M70436 | [Metric cones and ordered sums](RationalAbc/Lifts/ConeDefinitions.lean) · [Checked](VERIFICATION.md#geodesics-rays-and-cone-operations) |
| P.M71072 | [Parameters](RationalAbc/PreliminaryBounds.lean) · [Choices and stage system](RationalAbc/PreliminarySelection.lean) · [Rule test](RationalAbc/Fixed/WellFormed.lean) · [Checked](VERIFICATION.md#parameters-and-stage-systems) |
| P.M71103 | [Indicators and a bounded integral](RationalAbc/LocalEstimate/FiltrationIndicators.lean) · [Checked](VERIFICATION.md#indicators-and-the-greatest-maximizing-step) |
| P.M71112 | [Norm bounds using infinite places and house](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#integral-approximation-norms-and-heights) |
| P.M71116 | [Expand the ordered digit product](RationalAbc/LocalEstimate/SlotExpansion.lean) · [Checked](VERIFICATION.md#slot-expansions-from-integer-resolutions) |
| P.M71133 | [Splitting pairs inside a closed sublattice](RationalAbc/LocalEstimate/JointCells.lean) · [Checked](VERIFICATION.md#boolean-cells-and-l-coordinates) |
| P.M71159 | [Relative length and Cauchy sequences](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M71222 | [Weighted norms, successive minima and perturbed bases](EffectiveSubspace/BranchB1.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M71398 | [Logarithmic weight bounds at both stages](EffectiveRoth/PointWeights.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M71548 | [Bound an ideal power on a closed coordinate support](RationalAbc/Elimination/ClosedSupportPower.lean) · [Checked](VERIFICATION.md#the-determinant-and-the-closed-support-bound) |
| P.M72098 | [Forgetting fresh coordinates](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M72296 | [Interlaced tails and the paired decomposition of weights](RationalAbc/ExchangeWeights.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M72643 | [Weighted filtration and a monic relation](RationalAbc/Elimination/WeightedFiltration.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M72799 | [The pointed lift](RationalAbc/LocalEstimate/PointedLift.lean) · [Checked](VERIFICATION.md#a-pointed-lift-for-every-approximate-action-in-range) |
| P.M72803 | [Closing conditions on the steps](RationalAbc/LocalEstimate/FiltrationOperations.lean) · [Checked](VERIFICATION.md#filtration-sums-and-changes-of-level) |
| P.M72871 | [Gaussian steps and lattice distance](RationalAbc/LocalEstimate/GaussianCuts.lean) · [Checked](VERIFICATION.md#gaussian-steps-and-their-distances) |
| P.M72925 | [Normalized heights of the factors lie between zero and one](RationalAbc/SelectionErrors.lean) · [Checked](VERIFICATION.md#rule-selection) |
| P.M73054 | [Prime selection in number fields](EffectiveSubspace/SubspaceBranchA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M73078 | [Splitting and transfer](RationalAbc/Transfers/Relation.lean) · [Shared join lemma](RationalAbc/Transfers/Copy.lean) · [Checked](VERIFICATION.md#separating-the-relation-and-its-error) |
| P.M73290 | [From a fixed tolerance to eventual lifts](RationalAbc/LocalEstimate/TraceApproximation.lean) · [Checked](VERIFICATION.md#uniform-lifts-and-the-traced-grid) |
| P.M74361 | [A measure with prescribed tails](RationalAbc/LocalEstimate/FiltrationMeasures.lean) · [Checked](VERIFICATION.md#the-joint-measure-of-two-filtrations) |
| P.M74467 | [Uniform residues from aligned integer intervals](RationalAbc/UniformRemainders.lean) · [Checked](VERIFICATION.md#prime-selection) |
| P.M74499 | [Growth](RationalAbc/Growth.lean) and [explicit cutoff](RationalAbc/Cutoff.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M74503 | [Strict weighted dimension inequality](RationalAbc/Weights/Dimension.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M74519 | [Two bounded-degree decompositions of a binary monomial](EffectiveRoth/BinaryForms.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M74725 | [Witness level](EffectiveRoth/WitnessParameters.lean) and [explicit cutoff](EffectiveRoth/ExplicitCutoff.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M75506 | [Alternative witness assemblies](EffectiveRoth/AlternativeBounds.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M75652 | [Choosing a uniform bound](RationalAbc/LocalEstimate/UniformGrid.lean) · [Checked](VERIFICATION.md#one-tolerance-for-every-finite-grid) |
| P.M75696 | [Half-scale distance in a metric cone](RationalAbc/Lifts/HalfScaleDistance.lean) · [Checked](VERIFICATION.md#metric-ingredients-for-the-lift-estimates) |
| P.M76083 | [Shifts and units](RationalAbc/LocalEstimate/RelativeMonomials.lean) · [Checked](VERIFICATION.md#monomial-shifts-and-lowweight-coefficients) |
| P.M76110 | [Upper comparison from polynomial spans](RationalAbc/LocalEstimate/RelativeUpper.lean) · [Checked](VERIFICATION.md#comparing-relative-lengths-through-the-gaussian-grid) |
| P.M76242 | [Sum over excess constraints](RationalAbc/Weights/Excess.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M76405 | [Infinite and finite norm bounds for heights](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M76425 | [Completion and dense morphisms](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M76538 | [Specializing the truncated inverse](RationalAbc/UniformTransfer/InverseSpecialization.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M76710 | [All three coefficient laws](RationalAbc/LocalEstimate/RelativeCoefficientProjections.lean) · [Checked](VERIFICATION.md#constructing-the-coefficient-projections) |
| P.M76977 | [Witt vector Verschiebung and coefficient lemmas](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M77181 | [Logarithmic gap](RationalAbc/LogGap.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M77216 | [Final comparison of the normalized lengths](RationalAbc/LocalEstimate/CombineLocalBounds.lean) · [Checked](VERIFICATION.md#comparing-upper-and-lower-lengths) |
| P.M77540 | [From CN to the four-point bound](RationalAbc/Lifts/GeodesicInequalities.lean) · [Checked](VERIFICATION.md#geodesic-inequalities-limits-and-isometries) |
| P.M77618 | [Witt coordinate substitution](RationalAbc/Membership/CoordinateSubstitution.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M77897 | [A sufficient condition for associativity](RationalAbc/LocalEstimate/FiltrationApproximation.lean) · [Checked](VERIFICATION.md#finite-approximations-and-addition) |
| P.M77914 | [Adelic frames, lattices, compound matrices and subspace heights](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M78226 | [Construct the graded action](RationalAbc/LocalEstimate/GridBlocks.lean) · [Checked](VERIFICATION.md#the-induced-grid-and-its-action) |
| P.M78240 | [A field count with a discriminant cutoff](ClassGroupsAndFields/Basic.lean) · [Checked](VERIFICATION.md#counting-number-fields) |
| P.M78287 | [Count ideal factors in the box determinant](RationalAbc/Elimination/DeterminantPower.lean) · [Checked](VERIFICATION.md#the-determinant-and-the-closed-support-bound) |
| P.M78561 | [Extend grid vanishing to every integer point](RationalAbc/Elimination/GridExtensionCore.lean) · [Checked](VERIFICATION.md#grid-reductions) |
| P.M78830 | [Data and cutoffs for multi-unit witness assembly](EffectiveSubspace/SpineA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M78864 | [Witt matrix families and frame derivative specifications](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M78890 | [Joint laws from positive-orthant moment generating functions](RationalAbc/LocalEstimate/GaussianCombinations.lean) · [Checked](VERIFICATION.md#extending-gaussianity-beyond-the-positive-cone) |
| P.M79108 | [Weighted binary form bounds from one-stage prime selection and a witness](EffectiveRoth/ValueBounds.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M79233 | [Sums after two changes of level](RationalAbc/LocalEstimate/FiltrationOperations.lean) · [Checked](VERIFICATION.md#filtration-sums-and-changes-of-level) |
| P.M79590 | [Construct a relation supported on the retained variables at its leading coefficient](RationalAbc/Elimination/LeadingCoefficient.lean) · [Checked](VERIFICATION.md#constructing-the-leading-coefficient-relation) |
| P.M79791 | [Vanishing of low-weight projections](RationalAbc/LocalEstimate/RelativeProjection.lean) · [Checked](VERIFICATION.md#monomial-shifts-and-lowweight-coefficients) |
| P.M79861 | [Assembling an operator polynomial](RationalAbc/LocalEstimate/TracePolynomials.lean) · [Checked](VERIFICATION.md#polynomial-actions-on-the-quotient) |
| P.M79881 | [Frame scale, exponent and weight parameters](EffectiveSubspace/SubspaceWittSetup.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M80258 | [The mixed moment and addition](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M80769 | [Cauchy–Binet formula and compound matrix laws](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#compound-matrices-gaps-and-descent) |
| P.M80787 | [Morphisms on generators](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M80790 | [Local orders and prescribed projective zeros](RationalAbc/LocalOrders.lean) · [Checked](VERIFICATION.md#the-two-interpolation-degrees-and-the-best-score) |
| P.M81167 | [Extremal characterization of each step](RationalAbc/LocalEstimate/FiltrationIndicators.lean) · [Checked](VERIFICATION.md#indicators-and-the-greatest-maximizing-step) |
| P.M81490 | [Uniqueness of a truncated solution](RationalAbc/LocalEstimate/EulerCongruence.lean) · [Checked](VERIFICATION.md#an-integral-witt-character) |
| P.M81542 | [Remove a positive Witt coordinate](RationalAbc/Elimination/CoordinateRemoval.lean) · [Checked](VERIFICATION.md#coordinate-removal-and-elimination-over-the-base-field) |
| P.M81580 | [Extension from the recursive grid](RationalAbc/RecursiveGrid/Assembly.lean) · [Checked](VERIFICATION.md#from-the-witness-to-the-recursive-grid) |
| P.M81603 | [Uniqueness, marginals and second moments](RationalAbc/LocalEstimate/FiltrationMeasures.lean) · [Checked](VERIFICATION.md#the-joint-measure-of-two-filtrations) |
| P.M81629 | [Ordered filtrations and first moments](RationalAbc/LocalEstimate/FiltrationBounds.lean) · [Checked](VERIFICATION.md#step-constraints-and-first-moments) |
| P.M81685 | [The candidate distance](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M81871 | [Integer coefficients of Witt derivatives](RationalAbc/Elimination/WittRepresentationConvolution.lean) and [products of spans](RationalAbc/Elimination/DerivativePowerSlotSpan.lean) · [Checked](VERIFICATION.md#integer-coefficients-and-onecoordinate-witt-families) |
| P.M82031 | [Degree, weights and index sets](RationalAbc/Weights/Basic.lean) and [harmonic balance](RationalAbc/Harmonic.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M82246 | [Checking the filtration conditions](RationalAbc/LocalEstimate/CellMeasures.lean) · [Checked](VERIFICATION.md#recovering-a-measure-from-its-upper-tails) |
| P.M82554 | [Height identities and volume filtered normalized reduction](EffectiveSubspace/SubspaceBranchB.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M82888 | [Vanishing of ordinary partials throughout a slot](RationalAbc/Elimination/LevelZeroStrict.lean) · [Support](RationalAbc/Elimination/TopCoordinateSupport.lean) · [Exponents](RationalAbc/Elimination/FrobeniusObstruction.lean) · [Checked](VERIFICATION.md#eliminating-levels) |
| P.M83101 | [Locating the boundary by weight](RationalAbc/LocalEstimate/RelativeWeights.lean) · [Checked](VERIFICATION.md#weights-and-thresholds-after-lifting) |
| P.M83340 | [Definitions](RationalAbc/SizeWindow.lean) · [Geometric sums](RationalAbc/SizeMass.lean#L22) · [Level and mass estimates](RationalAbc/SizeMass.lean#L39) · [Checked](VERIFICATION.md#prime-selection) |
| P.M83421 | [Shifting a union of blocks](RationalAbc/LocalEstimate/PointedShifts.lean) · [Checked](VERIFICATION.md#shift-operators-for-the-pointed-lift) |
| P.M83425 | [Assemble the grid action](RationalAbc/LocalEstimate/GridAssembly.lean) · [Checked](VERIFICATION.md#eventual-grid-approximations) |
| P.M83562 | [Complements at atoms](RationalAbc/LocalEstimate/FiltrationOpposition.lean) · [Checked](VERIFICATION.md#opposition-images-and-cancellation) |
| P.M83693 | [Distances in small filtration quotients](RationalAbc/LocalEstimate/QuotientMetric.lean) · [Checked](VERIFICATION.md#distances-in-small-filtration-quotients) |
| P.M83716 | [Propagating lift errors through lattice words](RationalAbc/LocalEstimate/GeometryLifts.lean) and [integration](Integration/LiftWordBounds.lean) · [Checked](VERIFICATION.md#concrete-lift-estimates) |
| P.M84377 | [Divisibility from a gap in the support](RationalAbc/Auxiliary/Divisibility.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M84465 | [Explicit height for the local estimate](RationalAbc/LocalEstimate/Height.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M84579 | [Determinant bounds and sorted proximity sums](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M84607 | [Matrix presentation and descent](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M85002 | [Grid extension and elimination](RationalAbc/Elimination/Assembly.lean) and [integration](Integration/Elimination.lean) · [Checked](VERIFICATION.md#assembly-of-grid-extension-and-elimination) |
| P.M85093 | [Good reduction outside the primes dividing a bounded resultant product](EffectiveRoth/GoodReduction.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M85644 | [Variable support of divisors](RationalAbc/Elimination/Support.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M86073 | [Averaging one step at a time](RationalAbc/Lifts/GeodesicOrbits.lean) · [Checked](VERIFICATION.md#invariant-centers-and-averages-over-finite-orbits) |
| P.M86354 | [Witt pseudo-inverses and minor elimination ideals](EffectiveSubspace/Basic.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M86419 | [Construct the shifted thresholds](RationalAbc/LocalEstimate/ThresholdConstruction.lean) · [Checked](VERIFICATION.md#thresholds-on-weighted-gaussian-coordinates) |
| P.M86572 | [A Bézout identity for lifted factors](RationalAbc/UniformTransfer/BezoutIdentities.lean) · [Checked](VERIFICATION.md#substitution-and-lifting-through-the-stages) |
| P.M86611 | [One joint model for all coordinates](RationalAbc/LocalEstimate/JointCells.lean) · [Checked](VERIFICATION.md#boolean-cells-and-l-coordinates) |
| P.M86852 | [Extremal weights in products](RationalAbc/Elimination/ProductWeights.lean) · [Checked](VERIFICATION.md#witt-support-and-grid-slices) |
| P.M86911 | [Cutoff reduction](RationalAbc/Reduction.lean) · [Checked](VERIFICATION.md#rational-abc-cutoffs-and-final-reductions) |
| P.M87160 | [Congruent points](RationalAbc/LocalEstimate/Congruence.lean), [Grid extension](RationalAbc/PreliminaryRules.lean), [Evaluation and congruence](RationalAbc/Fixed/Data.lean), [Stage summand](RationalAbc/TerminalReduction.lean), [Transfers](RationalAbc/Product/GridTransfers.lean), [Weights](RationalAbc/ProductWeights.lean) · [Checked](VERIFICATION.md#fullgrid-definitions) |
| P.M87291 | [The coordinate test for the tensor span](RationalAbc/LocalEstimate/TensorSpan.lean) · [Checked](VERIFICATION.md#admissible-spans-of-pure-tensors) |
| P.M87619 | [Adding a finite-range filtration](RationalAbc/LocalEstimate/FiltrationPairing.lean) · [Checked](VERIFICATION.md#joint-laws-and-the-mixed-moment) |
| P.M87874 | [Relative length of a block sum](RationalAbc/LocalEstimate/TraceProducts.lean) · [Checked](VERIFICATION.md#relative-length-and-products) |
| P.M87996 | [Integer costs away from q](RationalAbc/LocalEstimate/PrimeCosts.lean) · [Checked](VERIFICATION.md#summing-costs-over-the-prime-divisors) |
| P.M88377 | [Product null filtration and specialization weight bounds](EffectiveSubspace/MultivariateSpecialization.lean) · [Checked](VERIFICATION.md#multivariate-specialization) |
| P.M89110 | [Projection onto nested sets](RationalAbc/Lifts/GeodesicMeans.lean) · [Checked](VERIFICATION.md#products-projections-and-barycenters) |
| P.M89119 | [Multi-slot margin property](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#weighted-series-and-counting) |
| P.M89247 | [Leading terms after refactorization](RationalAbc/LocalEstimate/CharacterReversal.lean) · [Checked](VERIFICATION.md#reversing-the-level-index) |
| P.M89326 | [Mixed matrix maps and successive minima product bounds](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M89446 | [Simplex volumes, lattice counts and growth of Witt degree boxes](RationalAbc/LocalEstimate/BoxGrowth.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M89810 | [Weighted homogeneity and head extraction for auxiliary polynomials](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#auxiliary-polynomial-in-a-frame) |
| P.M90124 | [Specify the shift and the elimination data](RationalAbc/Elimination/EliminationData.lean) · [Checked](VERIFICATION.md#the-determinant-and-the-closed-support-bound) |
| P.M90542 | [Three-node scores and exceptional Frobenius powers](RationalAbc/ThreeNodeScore.lean) · [Checked](VERIFICATION.md#exceptional-scores-on-three-nodes) |
| P.M90617 | [Descend from an ideal power](RationalAbc/Elimination/IdealPowerDescent.lean) · [Checked](VERIFICATION.md#polynomial-elimination) |
| P.M90908 | [Clear denominators in the retained variables](RationalAbc/Elimination/ComplementField.lean) · [Checked](VERIFICATION.md#constructing-the-leading-coefficient-relation) |
| P.M91836 | [Simultaneous choice](RationalAbc/LocalEstimate/WittLifting.lean) · [Checked](VERIFICATION.md#choosing-duality-and-lifting-together) |
| P.M92045 | [Splitting multi-indices into two slots](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M92145 | [The duality data](RationalAbc/LocalEstimate/WittDuality.lean) · [Checked](VERIFICATION.md#choosing-duality-and-lifting-together) |
| P.M92319 | [Height and successive minima properties](EffectiveSubspace/SpineB.lean) · [Checked](VERIFICATION.md#adelic-frames-and-transfer-specifications) |
| P.M92571 | [Finite-range filtrations](RationalAbc/LocalEstimate/LatticeFiltrations.lean) · [Checked](VERIFICATION.md#real-filtrations-of-a-valued-lattice) |
| P.M93497 | [Surjectivity on every finite power](RationalAbc/LocalEstimate/MeasuredCompletion.lean) · [Checked](VERIFICATION.md#completing-measured-systems) |
| P.M93701 | [Reduce the one-slot zero criterion to level zero](RationalAbc/Elimination/OneSlotCriterion.lean) · [Checked](VERIFICATION.md#grid-reductions) |
| P.M93719 | [Weight bounds for Witt products](RationalAbc/UniformTransfer/ProductWeights.lean) · [Checked](VERIFICATION.md#uniform-transfer) |
| P.M93783 | [A duality map for N ≤ p](RationalAbc/LocalEstimate/DualCharacterImage.lean) · [Checked](VERIFICATION.md#choosing-duality-and-lifting-together) |
| P.M93886 | [General position and truncated proximity statements](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M94190 | [House bounds and divisibility of algebraic norms](MordellPlaneCurves/Arith/NumberFieldHeights.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M94229 | [Coupling the base space to a real coordinate](RationalAbc/LocalEstimate/CellMeasures.lean) · [Checked](VERIFICATION.md#recovering-a-measure-from-its-upper-tails) |
| P.M94397 | [Polynomial degree and coefficients](RationalAbc/WeightedPoint/PolynomialBounds.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M94612 | [Lower bound on the norm of a nonzero form](EffectiveRoth/Basic.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M94782 | [Witt polynomial families and monomial shift derivatives](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#loss-of-weight-under-differentiation) |
| P.M95519 | [Recovering pairing equality level by level](RationalAbc/LocalEstimate/FiltrationApproximation.lean) · [Checked](VERIFICATION.md#finite-approximations-and-addition) |
| P.M95557 | [Diagonal cutoffs](RationalAbc/LocalEstimate/LatticeUltraproduct.lean) · [Checked](VERIFICATION.md#ultraproducts-for-lattice-distance) |
| P.M95651 | [Witt-adic completeness and lifting simple roots](EffectiveRoth/WittHensel.lean) · [Checked](VERIFICATION.md#effective-roth) |
| P.M95757 | [The triangle inequality](RationalAbc/LocalEstimate/FiltrationMetric.lean) · [Checked](VERIFICATION.md#the-filtration-metric) |
| P.M96122 | [Specifications for unit sum reduction and parameters](EffectiveSubspace/SubspaceFiltrationCore.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M96138 | [Product formula estimates and frame transfer constants](EffectiveSubspace/SubspaceBranchB.lean) · [Checked](VERIFICATION.md#effective-subspace) |
| P.M96151 | [Real-valued length](RationalAbc/LocalEstimate/GeometryLattices.lean) · [Checked](VERIFICATION.md#subspaces-and-lattice-valuations) |
| P.M96164 | [A fixed point from a bounded orbit](RationalAbc/Lifts/GeodesicOrbits.lean) · [Checked](VERIFICATION.md#invariant-centers-and-averages-over-finite-orbits) |
| P.M96269 | [From subspace length to filtrations](RationalAbc/LocalEstimate/ValuedSubspaces.lean) · [Checked](VERIFICATION.md#subspace-lengths-and-morphisms) |
| P.M96308 | [Branch locus and the change of model](MordellPlaneCurves/BranchLocus.lean) · [Checked](VERIFICATION.md#planecurve-geometry) |
| P.M96790 | [Mean degree and harmonic sum](RationalAbc/Weights/Mean.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| P.M96915 | [Rational cuts of a family of measures](RationalAbc/LocalEstimate/FiltrationMeasures.lean) · [Checked](VERIFICATION.md#the-joint-measure-of-two-filtrations) |
| P.M97191 | [Multi-unit systems, witnesses and overhead bounds](EffectiveSubspace/SubspaceBranchA.lean) · [Checked](VERIFICATION.md#witness-records-and-the-volume-reduction) |
| P.M97898 | [Lifting maps between ultraproducts](RationalAbc/LocalEstimate/LatticeUltraproduct.lean) · [Checked](VERIFICATION.md#ultraproducts-for-lattice-distance) |
| P.M97954 | [Filtered sums and first scale](RationalAbc/Terminal/Upper.lean), [Grid and stage coordinates](RationalAbc/Terminal/Grid.lean) · [Checked](VERIFICATION.md#comparing-grid-and-stage-coordinates) |
| P.M98036 | [Decomposing homogeneous binary forms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) · [Checked](VERIFICATION.md#mordell-arithmetic) |
| P.M98171 | [Two-slot shifts and complement coefficient extraction](EffectiveSubspace/EliminationWittLift.lean) · [Checked](VERIFICATION.md#elimination-through-two-selected-coordinates) |
| P.M98521 | [Lifts](Integration/Lifts.lean) |
| P.M98918 | [Correcting the ray quotient](RationalAbc/Lifts/GeodesicEstimates.lean) · [Checked](VERIFICATION.md#ray-limits-boolean-cubes-and-mean-bounds) |
| P.M99057 | [Unit weight embedding](RationalAbc/ProductCutoff.lean), [Lifted factor and relation weights](RationalAbc/ProductWeights.lean) · [Checked](VERIFICATION.md#weight-bounds-for-the-lifted-inputs) |
| P.M99340 | [Adelic lattice minima and successive span constructions](EffectiveSubspace/BranchB1Helpers.lean) · [Checked](VERIFICATION.md#successive-minima-and-local-lattices) |
| P.M99666 | [Nilpotence up to the slot depth](RationalAbc/LocalEstimate/GradedCoefficients.lean) · [Checked](VERIFICATION.md#removing-a-frobenius-factor) |
| P.M99878 | [From midpoint geometry to order](RationalAbc/LocalEstimate/FiltrationOperations.lean) · [Checked](VERIFICATION.md#filtration-sums-and-changes-of-level) |
| Q.M07981 | [Row orders in a Sylvester determinant](RationalAbc/RecursiveGrid/ResultantWeights.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M11001 | [Separating one variable](RationalAbc/RecursiveGrid/SeparateVariable.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M18194 | [Recording monomial weights in one variable](RationalAbc/RecursiveGrid/Grading.lean) · [Checked](VERIFICATION.md#weighted-shifts-and-multiplicities) |
| Q.M19258 | [A chain rule with polynomial coefficients](RationalAbc/RecursiveGrid/CoefficientDerivation.lean) · [Checked](VERIFICATION.md#the-witt-shift-laws) |
| Q.M28248 | [Choosing a relatively prime partner](RationalAbc/RecursiveGrid/CoprimeShift.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M28478 | [Removing high multiplicities](RationalAbc/RecursiveGrid/Multiplicity.lean) · [Checked](VERIFICATION.md#weighted-shifts-and-multiplicities) |
| Q.M31110 | [Witt coefficient bounds via Laurent polynomials](RationalAbc/Weights/DegreeBound.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| Q.M32042 | [Shifts, triangular translations and weights](RationalAbc/RecursiveGrid/ShiftData.lean) · [Checked](VERIFICATION.md#weighted-shifts-and-multiplicities) |
| Q.M36501 | [Bounding the degree to order ratio](RationalAbc/RecursiveGrid/ResultantRatio.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M43683 | [Power truncation and shifted product decomposition](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#shifts-in-a-local-filtration) |
| Q.M49862 | [Weighted counts and the kernel of a matrix](RationalAbc/Weights/Kernel.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| Q.M54146 | [Eliminating the largest rank by a resultant](RationalAbc/RecursiveGrid/EliminateRank.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M54411 | [Level bounds and products of Witt digits](RationalAbc/Weights/LevelBound.lean) · [Checked](VERIFICATION.md#rational-abc-and-local-estimates) |
| Q.M56457 | [Product inequalities and weighted series bounds](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#weighted-series-and-counting) |
| Q.M56470 | [Forcing every partial in one slot to vanish](RationalAbc/RecursiveGrid/SlotDerivation.lean) · [Checked](VERIFICATION.md#the-witt-shift-laws) |
| Q.M62093 | [Recovering a polynomial in first digits](RationalAbc/RecursiveGrid.lean) · [Checked](VERIFICATION.md#rounding-the-recursive-grid-weights) |
| Q.M63624 | [Witt shifts detect irreducible polynomials](RationalAbc/RecursiveGrid/WittShifts.lean) · [Checked](VERIFICATION.md#the-witt-shift-laws) |
| Q.M63779 | [Shifted exponential weights and pole filtration](EffectiveSubspace/LinearFormReduction.lean) · [Checked](VERIFICATION.md#shifts-in-a-local-filtration) |
| Q.M77866 | [An existential bound for an elimination witness](RationalAbc/RecursiveGrid/UniformWitness.lean) · [Checked](VERIFICATION.md#the-recursive-resultant-estimate) |
| Q.M90070 | [The linear term of a Teichmüller shift](RationalAbc/RecursiveGrid/GhostRecurrence.lean) · [Checked](VERIFICATION.md#the-witt-shift-laws) |
| Q.M94296 | [Comparing individual coefficients](RationalAbc/RecursiveGrid/ShiftData.lean) · [Checked](VERIFICATION.md#weighted-shifts-and-multiplicities) |
| Q.M97701 | [Evaluating all Witt digits](RationalAbc/RecursiveGrid/Evaluation.lean) · [Checked](VERIFICATION.md#the-witt-shift-laws) |

The [low-weight projection proof](RationalAbc/LocalEstimate/Projection.md) covers P.M79791 through the final statement. The standalone coefficient lemmas use a more general operator algebra, so this passage is outside the whole-file count.

The [grid shift and unit argument](RationalAbc/LocalEstimate/GridShifts.md) covers P.M76083. It uses a smaller set of operator laws than the original grid record and stays outside the whole-file count.

## Reuse across projects

The last column counts paths whose contents are byte-identical to a file in the 2,511-module rational abc import tree. It measures possible reuse. Imports and notation must still be checked in each project.

| Project | Lean files | Matches in rational abc |
| --- | ---: | ---: |
| [project-01](https://math.mit.edu/~drew/alpoge-anon-claude/project-01/index.html) | 13,129 | 2,148 |
| [project-02](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html) | 11,459 | 2,148 |
| [project-03](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html) | 8,043 | 2,148 |
| [project-04](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html) | 7,806 | 2,148 |
| [project-05](https://math.mit.edu/~drew/alpoge-anon-claude/project-05/index.html) | 7,093 | 2,148 |
| [project-06](https://math.mit.edu/~drew/alpoge-anon-claude/project-06/index.html) | 6,154 | 2,148 |
| [project-07](https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html) | 4,787 | 2,148 |
| [project-08](https://math.mit.edu/~drew/alpoge-anon-claude/project-08/index.html) | 4,667 | 2,148 |
| [project-09](https://math.mit.edu/~drew/alpoge-anon-claude/project-09/index.html) | 4,236 | 2,059 |
| [project-10](https://math.mit.edu/~drew/alpoge-anon-claude/project-10/index.html) | 4,077 | 2,148 |
| [project-11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) | 3,435 | 2,511 |
| [project-12](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/index.html) | 3,283 | 2,059 |
| [project-13](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html) | 3,176 | 2,063 |
| [project-zeros](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html) | 6,525 | 71 |
| [project-zilber-pink](https://math.mit.edu/~drew/alpoge-anon-claude/project-zilber-pink/index.html) | 12,611 | 160 |

## Published statements

A statement can have multiple [proof entry points](data/targets.tsv). The table links full import trees and any standalone teaching proofs. The [coverage table](Edition/STATUS.md) also shows partial import trees. All links to library drafts here mark source coverage only. A checked result requires the complete readable proof to compile against the published statement with its dependencies and axioms reviewed.

| Public statement | Entry drafts by project and part | Library drafts and teaching proofs |
| --- | --- | --- |
| [AbcInequalityFields](Guides/AbcInequalityFields.md) | [13](EntryPoints/project-13/AbcInequalityFields.lean) | [3,173 modules](Edition/Statements/AbcInequalityFieldsProved.lean) |
| [AbcInequalityRationals](RATIONAL_ABC.md) | [11](EntryPoints/project-11/AbcInequalityRationals.lean) | [2,511 modules](Edition/Statements/AbcInequalityRationalsProved.lean) · [Conditional teaching draft](RationalAbc.lean) |
| [AbcInequalityRelative](Guides/AbcInequalityRelative.md) | [02 · B](EntryPoints/project-02/AbcInequalityRelativeB.lean), [13 · A](EntryPoints/project-13/AbcInequalityRelativeA.lean) | [Part A, 3,163 modules](Edition/Statements/AbcInequalityRelativeProvedA.lean) · [Part B, 3,475 modules](Edition/Statements/AbcInequalityRelativeProvedB.lean) |
| [ArtinHolomorphy](Guides/ArtinHolomorphy.md) | [zeros](EntryPoints/project-zeros/ArtinHolomorphy.lean) | [6,392 modules](Edition/Statements/ArtinHolomorphyProved.lean) |
| [BogomolovMiyaokaYau](Guides/BogomolovMiyaokaYau.md) | [02](EntryPoints/project-02/BogomolovMiyaokaYau.lean) | [8,257 modules](Edition/Statements/BogomolovMiyaokaYauProved.lean) |
| [BombieriLangConjecture](Guides/BombieriLangConjecture.md) | [01 · B](EntryPoints/project-01/BombieriLangConjectureB.lean), [05 · A](EntryPoints/project-05/BombieriLangConjectureA.lean) | [Part A, 3,503 modules](Edition/Statements/BombieriLangConjectureProvedA.lean) · [Part B, 3,418 modules](Edition/Statements/BombieriLangConjectureProvedB.lean) |
| [BombieriLangHeights](Guides/BombieriLangHeights.md) | [04 · A](EntryPoints/project-04/BombieriLangHeightsA.lean), [05 · C](EntryPoints/project-05/BombieriLangHeightsC.lean), [09 · D](EntryPoints/project-09/BombieriLangHeightsD.lean) | [Part A, 6,203 modules](Edition/Statements/BombieriLangHeightsProvedA.lean) · [Part C, 3,503 modules](Edition/Statements/BombieriLangHeightsProvedC.lean) · [Part D, 4,235 modules](Edition/Statements/BombieriLangHeightsProvedD.lean) |
| [BombieriLangHypersurface](Guides/BombieriLangHypersurface.md) | [04](EntryPoints/project-04/BombieriLangHypersurface.lean) | [5,859 modules](Edition/Statements/BombieriLangHypersurfaceProved.lean) |
| [ClassGroupsAndFields](Guides/ClassGroupsAndFields.md) | [11](EntryPoints/project-11/ClassGroupsAndFields.lean) | [3,011 modules](Edition/Statements/ClassGroupsAndFieldsProved.lean) |
| [DedekindConjecture](Guides/DedekindConjecture.md) | [zeros · C](EntryPoints/project-zeros/DedekindConjectureC.lean), [zeros · E](EntryPoints/project-zeros/DedekindConjectureE.lean) | [Part C, 6,402 modules](Edition/Statements/DedekindConjectureProvedC.lean) · [Part E, 6,402 modules](Edition/Statements/DedekindConjectureProvedE.lean) |
| [EffectiveFaltings](Guides/EffectiveFaltings.md) | [02](EntryPoints/project-02/EffectiveFaltings.lean) | [3,873 modules](Edition/Statements/EffectiveFaltingsProved.lean) |
| [EffectiveFaltingsCosets](Guides/EffectiveFaltingsCosets.md) | [05](EntryPoints/project-05/EffectiveFaltingsCosets.lean) | [3,876 modules](Edition/Statements/EffectiveFaltingsCosetsProved.lean) |
| [EffectiveMordell](Guides/EffectiveMordell.md) | [03](EntryPoints/project-03/EffectiveMordell.lean) | [3,648 modules](Edition/Statements/EffectiveMordellProved.lean) |
| [EffectiveMordellSharp](Guides/EffectiveMordellSharp.md) | [03 · A](EntryPoints/project-03/EffectiveMordellSharpA.lean), [06 · B](EntryPoints/project-06/EffectiveMordellSharpB.lean) | [Part A, 2,963 modules](Edition/Statements/EffectiveMordellSharpProvedA.lean) · [Part B, 4,263 modules](Edition/Statements/EffectiveMordellSharpProvedB.lean) |
| [EffectiveRidout](Guides/EffectiveRidout.md) | [03](EntryPoints/project-03/EffectiveRidout.lean) | [3,003 modules](Edition/Statements/EffectiveRidoutProved.lean) |
| [EffectiveRoth](Guides/EffectiveRoth.md) | [11](EntryPoints/project-11/EffectiveRoth.lean) | [2,564 modules](Edition/Statements/EffectiveRothProved.lean) · [Conditional reduction](EffectiveRoth.lean#L168-L177) · [Comparison coverage](EffectiveRoth/README.md) |
| [EffectiveShafarevich](Guides/EffectiveShafarevich.md) | [02](EntryPoints/project-02/EffectiveShafarevich.lean) | [3,268 modules](Edition/Statements/EffectiveShafarevichProved.lean) |
| [EffectiveSubspace](Guides/EffectiveSubspace.md) | [11](EntryPoints/project-11/EffectiveSubspace.lean) | [2,716 modules](Edition/Statements/EffectiveSubspaceProved.lean) |
| [ErdosSzemeredi](Guides/ErdosSzemeredi.md) | [03](EntryPoints/project-03/ErdosSzemeredi.lean) | [3,736 modules](Edition/Statements/ErdosSzemerediProved.lean) |
| [ExtendedRiemannHypothesis](Guides/ERH.md) | [zeros · B](EntryPoints/project-zeros/ExtendedRiemannHypothesisB.lean) | [Part B, 3,707 modules](Edition/Statements/ExtendedRiemannHypothesisProvedB.lean) |
| [FourTermEquation](Guides/FourTermEquation.md) | [12 · A](EntryPoints/project-12/FourTermEquationA.lean) | [Part A, 3,282 modules](Edition/Statements/FourTermEquationProvedA.lean) |
| [FueterPolyaConjecture](Guides/FueterPolyaConjecture.md) | [05 · B](EntryPoints/project-05/FueterPolyaConjectureB.lean), [07 · A](EntryPoints/project-07/FueterPolyaConjectureA.lean) | [Part A, 3,800 modules](Edition/Statements/FueterPolyaConjectureProvedA.lean) · [Part B, 4,149 modules](Edition/Statements/FueterPolyaConjectureProvedB.lean) |
| [FueterPolyaExplicit](Guides/FueterPolyaExplicit.md) | [03](EntryPoints/project-03/FueterPolyaExplicit.lean) | [3,008 modules](Edition/Statements/FueterPolyaExplicitProved.lean) |
| [HeightConjecture](Guides/HeightConjecture.md) | [03](EntryPoints/project-03/HeightConjecture.lean) | [6,211 modules](Edition/Statements/HeightConjectureProved.lean) |
| [LangSilvermanConjecture](Guides/LangSilvermanConjecture.md) | [01](EntryPoints/project-01/LangSilvermanConjecture.lean) | [9,943 modules](Edition/Statements/LangSilvermanConjectureProved.lean) |
| [MordellPlaneCurves](Guides/MordellPlaneCurves.md) | [11](EntryPoints/project-11/MordellPlaneCurves.lean) | [2,696 modules](Edition/Statements/MordellPlaneCurvesProved.lean) · [Geometry and arithmetic reduction · split selection remains](MordellPlaneCurves/README.md#why-two-cutoffs-matter) |
| [PolynomialValues](Guides/PolynomialValues.md) | [07 · A](EntryPoints/project-07/PolynomialValuesA.lean), [07 · B](EntryPoints/project-07/PolynomialValuesB.lean) | [Part A, 3,800 modules](Edition/Statements/PolynomialValuesProvedA.lean) · [Part B, 3,818 modules](Edition/Statements/PolynomialValuesProvedB.lean) |
| [SerreUniformityQuestion](Guides/SerreUniformityQuestion.md) | [04 · WB](EntryPoints/project-04/SerreUniformityQuestionWB.lean), [06 · WA](EntryPoints/project-06/SerreUniformityQuestionWA.lean), [07 · WD](EntryPoints/project-07/SerreUniformityQuestionWD.lean), [08 · WC](EntryPoints/project-08/SerreUniformityQuestionWC.lean) | [Part WA, 4,255 modules](Edition/Statements/SerreUniformityQuestionProvedWA.lean) · [Part WB, 3,993 modules](Edition/Statements/SerreUniformityQuestionProvedWB.lean) · [Part WC, 3,446 modules](Edition/Statements/SerreUniformityQuestionProvedWC.lean) · [Part WD, 3,480 modules](Edition/Statements/SerreUniformityQuestionProvedWD.lean) |
| [ShafarevichVarieties](Guides/ShafarevichVarieties.md) | [01 · A](EntryPoints/project-01/ShafarevichVarietiesA.lean), [01 · B](EntryPoints/project-01/ShafarevichVarietiesB.lean) | [Part A, 5,781 modules](Edition/Statements/ShafarevichVarietiesProvedA.lean) · [Part B, 7,391 modules](Edition/Statements/ShafarevichVarietiesProvedB.lean) |
| [SharpMordellConjecture](Guides/SharpMordellConjecture.md) | [02](EntryPoints/project-02/SharpMordellConjecture.lean) | [7,575 modules](Edition/Statements/SharpMordellConjectureProved.lean) |
| [SkolemPositivity](Guides/SkolemPositivity.md) | [03](EntryPoints/project-03/SkolemPositivity.lean) | [2,869 modules](Edition/Statements/SkolemPositivityProved.lean) |
| [SkolemProblem](Guides/SkolemProblem.md) | [03](EntryPoints/project-03/SkolemProblem.lean) | [3,109 modules](Edition/Statements/SkolemProblemProved.lean) |
| [SzpiroConjecture](Guides/SzpiroConjecture.md) | [05 · A](EntryPoints/project-05/SzpiroConjectureA.lean), [10 · B](EntryPoints/project-10/SzpiroConjectureB.lean) | [Part A, 4,558 modules](Edition/Statements/SzpiroConjectureProvedA.lean) · [Part B, 4,074 modules](Edition/Statements/SzpiroConjectureProvedB.lean) |
| [SzpiroConjectureSharp](Guides/SzpiroConjectureSharp.md) | [01 · F](EntryPoints/project-01/SzpiroConjectureSharpF.lean), [10 · Q](EntryPoints/project-10/SzpiroConjectureSharpQ.lean) | [Part F, 4,466 modules](Edition/Statements/SzpiroConjectureSharpProvedF.lean) · [Part Q, 4,074 modules](Edition/Statements/SzpiroConjectureSharpProvedQ.lean) |
| [TorsionConjecture](Guides/TorsionConjecture.md) | [01](EntryPoints/project-01/TorsionConjecture.lean) | [6,566 modules](Edition/Statements/TorsionConjectureProved.lean) |
| [UniformBombieriLang](Guides/UniformBombieriLang.md) | [04](EntryPoints/project-04/UniformBombieriLang.lean) | [6,043 modules](Edition/Statements/UniformBombieriLangProved.lean) |
| [UniformMordellCount](Guides/UniformMordellCount.md) | [08](EntryPoints/project-08/UniformMordellCount.lean) | [3,740 modules](Edition/Statements/UniformMordellCountProved.lean) |
| [UniformMordellCountSharp](Guides/UniformMordellCountSharp.md) | [03 · C](EntryPoints/project-03/UniformMordellCountSharpC.lean), [08 · M](EntryPoints/project-08/UniformMordellCountSharpM.lean) | [Part C, 4,249 modules](Edition/Statements/UniformMordellCountSharpProvedC.lean) · [Part M, 3,739 modules](Edition/Statements/UniformMordellCountSharpProvedM.lean) |
| [VojtaConjecture](Guides/VojtaConjecture.md) | [06](EntryPoints/project-06/VojtaConjecture.lean) | [5,087 modules](Edition/Statements/VojtaConjectureProved.lean) |
| [ZilberPinkConjecture](Guides/ZilberPinkConjecture.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkConjectureC.lean) | [Part C, 12,518 modules](Edition/Statements/ZilberPinkConjectureProvedC.lean) |
| [ZilberPinkHeights](Guides/ZilberPinkHeights.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkHeightsC.lean) | [Part C, 12,525 modules](Edition/Statements/ZilberPinkHeightsProvedC.lean) |
