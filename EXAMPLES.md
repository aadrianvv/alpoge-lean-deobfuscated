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

## Pick a question

Use the name in the first column in place of `Doubling`.

| Example | Question and guide |
| --- | --- |
| `Doubling` | [How many doublings suffice, and what does the logarithmic cost add up to?](Doubling/README.md) |
| `GridSpacing` | [How much precision is lost when the grid size is rounded?](GridSpacing/README.md) |
| `LogGrowth` | [When does a positive power beat a logarithmic factor?](LogGrowth/README.md) |
| `ProgressionBounds` | [Which half-open window contains enough points?](ProgressionBounds/README.md) |
| `Notes/ProgressionRadicals` | [How do thirty selected progression terms give two radical bounds?](Notes/ProgressionRadicals/README.md) |
| `FourTermEquation` | [Why does splitting one summand preserve nondegeneracy?](FourTermEquation/README.md) |
| `AdicRootLifting` | [Why does one Newton step square the error ideal?](AdicRootLifting/README.md) |
| `KloostermanMoments` | [How many pairs have the same sum and the same reciprocal sum?](KloostermanMoments/README.md) |
| `ErdosSzemeredi` | [Why do conditional copies preserve the marginals, and how does prediction loss bound entropy?](ErdosSzemeredi/README.md) |
| `PrimeIntervals` | [How does the Chebyshev estimate control the prime logarithms between x and 4x?](PrimeIntervals/README.md) |
| `EulerDerivative` | [Where do the three terms in the logarithmic derivative come from?](EulerDerivative/README.md) |
| `RightHalfPlane` | [How can primitives on disks give a primitive on a half-plane?](RightHalfPlane/README.md) |
| `ArtinHolomorphy` | [When can a product with negative powers be extended across its singularities?](ArtinHolomorphy/README.md) |
| `SkolemZero` | [Remove a trailing zero](SkolemZero/README.md), [evaluate a padded recurrence](SkolemZero/ComputePaddedRecurrenceTerms.md) and [describe periodic zeros](SkolemZero/DescribePeriodicZeros.md). [Combine all three under explicit arithmetic bounds](SkolemZero/ReadableZeroSetRoute.md), or [decide whether any zero exists by bounded search](SkolemZero/ReadableBoundedDecisionRoute.md). |
| `SkolemPositivity` | [What decision tests follow from an effective class dichotomy?](SkolemPositivity/README.md) |
| `PolynomialValues` | [Which rays make a quadratic polynomial linear in the ray parameter?](PolynomialValues/README.md) |
| `FueterPolya` | [How can a radical bound rule out a collision of weighted odd powers?](FueterPolya/README.md) |
| `UniformBombieriLang` | [Why pass to a larger field to find a tuple with exactly the required relations?](UniformBombieriLang/README.md) |
| `ZilberPink` | [How do finitely many optimal subvarieties give a finite cover of atypical ones?](ZilberPink/README.md) |
| `SzpiroRationals` | [How does rational abc bound the invariants of a minimal Weierstrass equation?](SzpiroRationals/README.md#use-the-published-abc-proof) |
| `WorkedExamples` | [Why do the explicit rational abc bounds imply the ordinary inequality for every positive ε?](WorkedExamples/README.md) This one uses the entire rational abc proof. |

## Add an example

Keep the teaching proof and its comparison in separate files. Give the
comparison a name beginning with `Check` and import the proof there.
Use one import per line. Include the original declaration, its hypotheses
and the scope of the check in a short guide. See the
[contribution instructions](CONTRIBUTING.md#trace-the-mathematics) for
the provenance and review requirements.
