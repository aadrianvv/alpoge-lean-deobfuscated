# Short proofs to read and run

These examples unpack particular arguments in the Lean projects of Alpöge,
Anonymous and Claude. Each guide links to the source passage and describes
what its comparison tests. The teaching contributions belong to their
respective authors. For the status of a **complete statement**, see the
[entry table](EntryPoints/README.md#results). A checked example can cover
just one lemma in a much longer argument.

## Try one

Start with the logarithmic doubling estimate. It gives the explicit constant
181 and checks that the resulting existential statement has the published type.

```sh
python3 scripts/check_examples.py Doubling --plan
lake env python3 scripts/check_examples.py Doubling
```

The first command lists the inputs without invoking Lean. The second asks
Lake to build the dependencies, compiles the local proofs in import order,
then runs every check in the selected directory. It uses temporary objects
for the local proofs and keeps Lake’s dependency cache. Follow the
[setup instructions](Edition/README.md#lean-build-records) first. Even a
short example can import a large part of the library.

## Which examples have passed Lean?

The [replay records](data/example-checks.tsv) list examples whose checks ran
successfully. Each row covers every `Check*.lean` file in that directory.
The fingerprint includes the proofs, checks, transitive library sources and
pinned build configuration. A change to any of those inputs makes the record
stale. An example without a row has no recorded replay yet.

After reviewing an example, use `lake env python3 scripts/check_examples.py Doubling --record`
with the appropriate directory name to save a fresh result. The source checks
recompute the fingerprints. The guide for each example describes what its
Lean checks establish. Replaying an excerpt gives no extra credit toward a
complete statement or whole-file translation.

## Pick a question

Use the name in the first column in place of `Doubling`.

| Example | Question and guide |
| --- | --- |
| `Doubling` | [How many doublings suffice, and what does the logarithmic cost add up to?](Doubling/README.md) |
| `GridSpacing` | [How much precision is lost when the grid size is rounded?](GridSpacing/README.md) |
| `LogGrowth` | [When does a positive power beat a logarithmic factor?](LogGrowth/README.md) |
| `ProgressionBounds` | [Which half-open window contains enough points?](ProgressionBounds/README.md) |
| `FourTermEquation` | [Why does splitting one summand preserve nondegeneracy?](FourTermEquation/README.md) |
| `AdicRootLifting` | [Why does one Newton step square the error ideal?](AdicRootLifting/README.md) |
| `KloostermanMoments` | [How does counting reciprocal pairs bound a Kloosterman sum?](KloostermanMoments/README.md) |
| `ErdosSzemeredi` | [Why do conditional copies preserve the marginals, and how does prediction loss bound entropy?](ErdosSzemeredi/README.md) |
| `PrimeIntervals` | [How does the Chebyshev estimate control the prime logarithms between x and 4x?](PrimeIntervals/README.md) |
| `EulerDerivative` | [Where do the three terms in the logarithmic derivative come from?](EulerDerivative/README.md) |
| `RightHalfPlane` | [How can primitives on disks give a primitive on a half-plane?](RightHalfPlane/README.md) |
| `ArtinHolomorphy` | [When can a product with negative powers be extended across its singularities?](ArtinHolomorphy/README.md) |
| `SkolemZero` | [Remove a trailing zero](SkolemZero/README.md), [evaluate a padded recurrence](SkolemZero/ComputePaddedRecurrenceTerms.md) and [describe periodic zeros](SkolemZero/DescribePeriodicZeros.md). [Combine all three under explicit arithmetic bounds](SkolemZero/ReadableZeroSetRoute.md), or [decide whether any zero exists by bounded search](SkolemZero/ReadableBoundedDecisionRoute.md). For the inputs, see the [exponent bound from height estimates](SkolemZero/ExponentialZeroHeightBound.md) and [computability of the cubic coefficient](SkolemZero/CubicDiscriminantCoefficient.md). |
| `Notes/SkolemOrderInduction` | [How can a periodic zero-set bound survive a drop in recurrence order?](Notes/SkolemOrderInduction/README.md) |
| `Notes/ComplexGaussianFourier` | [The Fourier transform of a Gaussian on the complex plane](Notes/ComplexGaussianFourier/README.md) |
| `Notes/GaussianFourierFirstMoment` | [How does the Gaussian's first Fourier moment follow from its derivative?](Notes/GaussianFourierFirstMoment/README.md) |
| `Notes/HolomorphicAreaMultiplicity` | [How does a fibre bound give a holomorphic area bound?](Notes/HolomorphicAreaMultiplicity/README.md) |
| `Notes/ComplexAutomorphismOrbits` | [Why a finite orbit forces membership in the embedded algebraic closure](Notes/ComplexAutomorphismOrbits/README.md) |
| `Notes/LaurentSeriesIntegralClosure` | [Why a finite separable Laurent extension is again a Laurent-series field](Notes/LaurentSeriesIntegralClosure/README.md) |
| `Notes/CyclotomicFrobeniusCongruence` | [Why the cyclotomic automorphism becomes a power map modulo a prime](Notes/CyclotomicFrobeniusCongruence/README.md) |
| `Notes/AnalyticPicardSelection` | [Why does the selected Picard fixed point depend analytically on the parameters?](Notes/AnalyticPicardSelection/README.md) |
| `Notes/RationalPrimeIdealNorm` | [Why the norm labels rational prime ideals](Notes/RationalPrimeIdealNorm/README.md) |
| `Notes/PrimePowerDirichletWeight` | [Why the logarithmic weight survives a change of prime-power base](Notes/PrimePowerDirichletWeight/README.md) |
| `Notes/PrimeToPUnity` | [Why does a p-adic unit exponent separate nearby roots of unity?](Notes/PrimeToPUnity/README.md) |
| `Notes/SkolemCutoffComputability` | [How can the Skolem period and both cutoffs be computed from A and C?](Notes/SkolemCutoffComputability/README.md) |
| `Notes/ExplicitSkolemTowerCutoff` | [How do both internal Skolem cutoffs fit under the published tower bound?](Notes/ExplicitSkolemTowerCutoff/README.md) |
| `Notes/SkolemClassIndexCutoff` | [Why can neither kind of late zero survive in a residue class?](Notes/SkolemClassIndexCutoff/README.md) |
| `Notes/SkolemResidueGrouping` | [How are recurrence terms grouped on a residue class?](Notes/SkolemResidueGrouping/README.md) |
| `SkolemPositivity` | [What decision tests follow from an effective class dichotomy?](SkolemPositivity/README.md) |
| `PolynomialValues` | [Which rays make a quadratic polynomial linear in the ray parameter?](PolynomialValues/README.md) |
| `Notes/BoundedVariationShift` | [How does bounded variation control vertical Laplace decay?](Notes/BoundedVariationShift/README.md) |
| `Notes/LogJacobianRatios` | [Why does a ratio of log Jacobians survive a change of derivations?](Notes/LogJacobianRatios/README.md) |
| `Notes/MinorCoordinates` | [How many minor ratios must we check?](Notes/MinorCoordinates/README.md) |
| `Notes/PolynomialFieldGenerator` | [How can two polynomials share a parameter that their new coordinates recover rationally?](Notes/PolynomialFieldGenerator/README.md) |
| `Notes/CofiniteIntegralParametrization` | [How can integer curve points be recovered by integer parameters outside a finite exception?](Notes/CofiniteIntegralParametrization/README.md) |
| `FueterPolya` | [How can a radical bound rule out a collision of weighted odd powers?](FueterPolya/README.md) |
| `UniformBombieriLang` | [Generic tuples](UniformBombieriLang/README.md), [linear pullback](UniformBombieriLang/LinearPullback.md), [conditional projection](UniformBombieriLang/ProjectionDominance.md), and [bounded-cover separators](UniformBombieriLang/CoveredSetSeparator.md) |
| `ZilberPink` | [How do finitely many optimal subvarieties give a finite cover of atypical ones?](ZilberPink/README.md) |
| `SzpiroRationals` | [How does rational abc bound the invariants of a minimal Weierstrass equation?](SzpiroRationals/README.md#use-the-published-abc-proof) |
| `Notes/DominantTermLowerBound` | [Why does the dominant-term lower bound use the generated field?](Notes/DominantTermLowerBound/README.md) |
| `Notes/ProjectiveTriples` | [How can a matrix send three projective points to three prescribed targets?](Notes/ProjectiveTriples/README.md) |
| `Notes/FiniteIntegralFibres` | [How can a finite integral fibre be separated by one element?](Notes/FiniteIntegralFibres/README.md) |
| `Notes/UnitDerivatives` | [Why is the logarithmic derivative bounded by one?](Notes/UnitDerivatives/README.md) |
| `Notes/LagrangeCoefficients` | [How can samples pick out a single coefficient?](Notes/LagrangeCoefficients/README.md) |
| `Notes/PrimeFactorization` | [Why does a sum over all primes recover a logarithm?](Notes/PrimeFactorization/README.md) |
| `Notes/SharedSelection` | [How does one prime-selection bound serve abc, Roth and the Subspace Theorem?](Notes/SharedSelection/README.md) |
| `Notes/RothExceptions` | [Which integer pairs can approximate an algebraic number exceptionally well?](Notes/RothExceptions/README.md) |
| `Notes/ClassTorsion` | [Which class group bound works for every field of a given degree?](Notes/ClassTorsion/README.md) |
| `Notes/CountingFields` | [How does restricting permutation indices improve the field count?](Notes/CountingFields/README.md) |
| `Notes/SampledColors` | [How many interpolation nodes suffice to copy a color?](Notes/SampledColors/README.md) |
| `Notes/CurveNorthcott` | [Why does a height bound give finitely many points on a plane curve?](Notes/CurveNorthcott/README.md) |
| `Notes/SkolemSigns` | [Can a recurrence have only finitely many negative terms?](Notes/SkolemSigns/README.md) |
| `Notes/EqualitySelector` | [How can one coefficient test whether all labels agree?](Notes/EqualitySelector/README.md) |
| `Notes/SeparatingDifferentials` | [When do the coordinate differentials form a basis?](Notes/SeparatingDifferentials/README.md) |
| `Notes/HyperplaneCover` | [Why can a finite set of hyperplanes work for every exponent loss?](Notes/HyperplaneCover/README.md) |
| `Notes/CopyCost` | [What does it cost to copy a common color?](Notes/CopyCost/README.md) |
| `Notes/SkolemPeriod` | [How does a list of progressions give a periodic zero set?](Notes/SkolemPeriod/README.md) |
| `Notes/CubicDiscriminantBound` | [Why does a generating tuple give a cubic discriminant bound?](Notes/CubicDiscriminantBound/README.md) |
| `Notes/MahlerDiscriminant` | [How can one product cancellation prove the Mahler discriminant bound?](Notes/MahlerDiscriminant/README.md) |
| `Notes/MahlerHeightBalance` | [How can a root-height bound give an explicit Mahler cap?](Notes/MahlerHeightBalance/README.md) |
| `Notes/RootFreeMahler` | [How do two root-free blocks force a Mahler obstruction?](Notes/RootFreeMahler/README.md) |
| `Notes/ConsecutiveSquareRigidity` | [How can a powerful-value obstruction force consecutive squares?](Notes/ConsecutiveSquareRigidity/README.md) |
| `Notes/TensorPowers` | [Why does a polynomial degeneration give a valuation inequality?](Notes/TensorPowers/README.md) |
| `Notes/RationalBoxes` | [How can one polynomial encode a tuple of rationals?](Notes/RationalBoxes/README.md) |
| `Notes/RecurrenceTails` | [How far must we search for the first negative term?](Notes/RecurrenceTails/README.md) |
| `Notes/RidoutExamples` | [How does taking no finite places recover the real approximation bound?](Notes/RidoutExamples/README.md) |
| `Notes/MordellCoordinates` | [How does a height bound give finitely many points?](Notes/MordellCoordinates/README.md) |
| `Notes/NumberFieldHeightExtension` | [How does logarithmic tuple height scale under a field extension?](Notes/NumberFieldHeightExtension/README.md) |
| `Notes/PathHeight` | [How much height can a detour add?](Notes/PathHeight/README.md) |
| `Notes/BooleanDiagonals` | [Why does copying one bit give submodularity?](Notes/BooleanDiagonals/README.md) |
| `Notes/TriangleSlice` | [How does a triangle of edge tests produce a diagonal?](Notes/TriangleSlice/README.md) |
| `Notes/TorsionOrbit` | [What does full Galois image tell us about a torsion point?](Notes/TorsionOrbit/README.md) |
| `WorkedExamples` | [Why do the explicit rational abc bounds imply the ordinary inequality for every positive ε?](WorkedExamples/README.md) This one uses the entire rational abc proof. |

## Add an example

Keep the teaching proof and its comparison in separate files. Give the
comparison a name beginning with `Check` and import the proof there.
Use one import per line. Include the original declaration, its hypotheses
and the scope of the check in a short guide. See the
[contribution instructions](CONTRIBUTING.md#trace-the-mathematics) for
the provenance and review requirements.
