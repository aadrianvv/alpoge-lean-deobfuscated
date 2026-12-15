# Proof route and archive map

This map covers the adapted teaching files, not all transitive imports of
the published theorem. All numbered modules below are from MIT's Alpöge,
Anonymous and Claude archive, project 03. See the block comments in each
file for declaration-level line ranges. Status is draft unless accompanied
by a successful comparison and axiom replay.

| Mathematical step | Source | Teaching file |
| --- | --- | --- |
| Weighted shift lowers multiplicity and proves independence of exponential polynomials | P.M43828, P.M97048 | [CoefficientIndependence](CoefficientIndependence.lean) |
| Construct bounded number-field data for the root expansion | P.M59894 | [EffectiveAlgebraicData](EffectiveAlgebraicData.lean) |
| Group equal powers of roots to construct each residue-class form | P.M35734 | [ClassFormDecomposition](ClassFormDecomposition.lean) |
| Compare forms on the union of their bases and transfer the count to an arbitrary form | P.M15990 | [ClassFormUniqueness](ClassFormUniqueness.lean) |
| Use Cesàro means to isolate a positive real dominant base | P.M12567 | [RealDominantRoot](RealDominantRoot.lean) |
| Find a second maximal-degree dominant base in the nonstable, nonoscillating case | P.M96673 | [ComplexDominantRoot](ComplexDominantRoot.lean) |
| Pair nonreal conjugate dominant bases; count degrees with multiplicity | P.M56468 | [DominantMultiplicityParity](DominantMultiplicityParity.lean) |
| Identify the same dominant sum in any class representation; show it is real | P.M75059 | [DominantPartInvariance](DominantPartInvariance.lean) |
| Show the dominant numerator outweighs the remainder | P.M05402 | [DominantRemainderEstimate](DominantRemainderEstimate.lean) |
| Transfer this dominance to the sign of the recurrence | P.M05302 | [EffectiveSignThreshold](EffectiveSignThreshold.lean) |
| Find a bounded negative window for an oscillating class | P.M53760 | [OscillatingNegativityWindows](OscillatingNegativityWindows.lean) |
| Obtain an effective nonnegativity cutoff for stable classes | P.M74638 | [EffectiveStableCutoff](EffectiveStableCutoff.lean) |
| Derive the critical normal form and its trigonometric sign alternatives | P.M70155 | [CriticalClassNormalForm](CriticalClassNormalForm.lean) |
| Bound the algebraic parameters in the multiplicity-six case | P.M51448 | [CriticalClassParameterBounds](CriticalClassParameterBounds.lean) |
| Find a bounded phase approximation in the noncritical case | P.M43685 | [BoundedPhaseSearch](BoundedPhaseSearch.lean) |
| Transfer the negative phase to the recurrence using sign agreement | P.M38139 | [CountSixNegativity](CountSixNegativity.lean) |
| Convert uniform class windows to two finite Boolean tests | P.M48845 | [DecisionsFromClassWindows](DecisionsFromClassWindows.lean) |
| Assemble the classification and the bounded-order result | P.M44675 | [ClassificationAssembly](ClassificationAssembly.lean) |
| Turn a valid coefficient list into a recurrence with a uniform height bound | P.M34347 | [ListToBoundedRecurrence](ListToBoundedRecurrence.lean) |
| Reduce simple recurrence inputs to dominant degree zero | P.M30657 | [SimpleRecurrences](SimpleRecurrences.lean) |
| Assemble the ten conclusions with two arithmetic inputs, then discharge them | P.M19548, P.M40932, Statements.SkolemPositivityProved | [CoreStatement](CoreStatement.lean), [ArithmeticInputs](ArithmeticInputs.lean), [PublishedStatement](PublishedStatement.lean) |

The two end products are different Boolean algorithms: the global test
inspects from index zero, whereas the ultimate test starts at the uniform
cutoff and only needs to cover the negative-witness window. An arbitrary
cutoff calculated for one class does not on its own decide either question.
The effective estimates are uniform over all classes of a bounded input,
and the proof treats the identically zero class separately.
