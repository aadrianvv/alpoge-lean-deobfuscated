# Why can neither kind of late zero survive?

After fixing a residue class, a Skolem recurrence is written as an
exponential-polynomial sum with no identically zero coefficient
polynomials. Write $m$ for the index **within that class**, $N$ for
the recurrence order, $M$ for the input height bound, and
`R = zeroThreshold N M` for the coefficient house bound. For a nonempty
grouped sum, the [proof](Proof.lean) rules out a zero with
`levelBound A C N M < m` in two ways:

1. If every coefficient evaluation vanishes, the first nonzero
   polynomial has integer root $m$. Its [Cauchy bound](IntegerRootFromConjugateCoefficients.lean)
   follows by choosing a conjugate where its integral leading
   coefficient has norm at least one. This gives
   $m\le R+1\le\texttt{levelBound}$; the extra term in the cutoff is
   nonnegative, regardless of the functions $A$ and $C$.
2. If some coefficient evaluation is nonzero, the given $A$ bounds
   the index of the vanishing exponential sum. The [height estimate](FormHeightFromIntegralHouseBounds.lean)
   uses a padded leading one to make the finite-place product one;
   the infinite-place product is bounded before taking the normalized
   logarithm. The [second branch](NonzeroEvaluationCutoff.lean) budgets
   the heights of the grouped bases and coefficient polynomials
   separately. The $C$ estimate uses the original generating roots.
   Each needed $A$ or $C$ entry lies in its rectangular sum, so
   the proof needs no monotonicity of either function.

The exact `ExponentialPolynomialZeroBounds A` and
`GeneratorDiscriminantBounds C` remain hypotheses. Only their validity,
not their computability, is used here. The discriminant predicate and
height data are shared with the
[cubic discriminant example](../CubicDiscriminantBound/README.md).
The chapter does not group the roots, handle the empty group, prove
arithmetic validity of $A$, or derive the full sequence cutoff or
decidability. For those later steps and their assumptions, see the
[Skolem zero-set route](../../SkolemZero/ReadableZeroSetRoute.md).

| Archive passage (project 03) | Teaching proof |
| --- | --- |
| [P.M97121:10–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97121.lean#L10-L20), `w640553`, and [P.M97121:22–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97121.lean#L22-L49), `w708533` | `existsConjugateNormAtLeastOne`, `integerRootAbsLeOfConjugateCoefficientBound` |
| [P.M55551:10–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L10-L14), `w439816`; [P.M55551:16–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L16-L60), `w343847`; [P.M55551:63–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55551.lean#L63-L68), `w275519` | `finitePlaceLeOneOfIntegral`, `formHeightLeLogOfPlaceBounds`, `formHeightLeLogOfIntegralHouseBound` |
| [P.M28172:18–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L18-L23), `w633393` | `entryLeRectangularSum` |
| [P.M28172:46–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L54) and [P.M28172:55–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L55-L86), the cases of `w366719` | `allEvaluationsVanishContradictsLateIndex`, `nonzeroEvaluationContradictsLateZero` |
| [P.M28172:46–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M28172.lean#L46-L86), both cases together | `lateZeroImpossibleForNonemptyGroupedForm` |

The [statement data](StatementData.lean) retain the formulas from
[P.M40951:17–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L17-L43) and the $A,C$ hypotheses from
[P.M44426:86–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L86-L99) and [P.M44426:139–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L139-L144).
These passages compare the local residue-class argument of `w366719`,
not the type of the entire enclosing recurrence theorem.

## Replay

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/SkolemClassIndexCutoff --plan
lake env python3 scripts/check_examples.py Notes/SkolemClassIndexCutoff
```

[Check.lean](Check.lean) compares 21 definition types and values and
nine full proof types, verifies the axiom sets, and checks that the
teaching proofs use the stated steps rather than their comparators.
The [original-passages fixture](Replay/OriginalPassages.lean) imports
only Mathlib. For each single branch, the opposite case is closed
using the explicit case hypothesis; the joint comparison replays both
cases verbatim with the original root and height lemmas supplied.
The receipt covers this fixture, not the original import closure.
To check that its marked blocks match the pinned original files:

```sh
python3 Notes/SkolemClassIndexCutoff/Replay/verify_archive.py --fetch
```

Use `--source-dir PATH` instead for the unpacked project's `src/P`
directory. The source verifier authenticates the complete source members
before comparing the marked line slices. Only the local checker imports
the fixture; the teaching proof does not.
