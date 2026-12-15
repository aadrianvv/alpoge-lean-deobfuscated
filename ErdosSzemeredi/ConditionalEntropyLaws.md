# Why does finer conditioning lower entropy?

If the observation `Z` determines `Y` on the support, the conditional
law given `Y` can be used as a predictor after observing `Z`. Each
`Z`-fibre is contained in the corresponding `Y`-fibre, so the possible
outcomes on a fine fibre carry at most the full coarse score mass. The
merged [log-loss proof](ConditionalCrossEntropy.lean) bounds `H(X | Z)`
by the expected loss of that predictor, which is exactly `H(X | Y)`.

A listed fibre can have mass zero: the archive requires nonnegative
weights, not strictly positive weights throughout its support. The
coarse score is zero in that branch. At an atom of positive weight
both denominator and observed cell mass are positive, so the logarithm
of their ratio can be expanded there. At a zero-weight atom the term
vanishes without using the logarithm law.

The [Lean proof](ConditionalEntropyLaws.lean) also rebuilds the exact
six-fact interface: nonnegative conditional entropy, the comparison
with no observation, the log bound by the number of possible outcomes,
monotonicity under finer conditioning, zero if the target is determined,
and the conditional chain rule. The outcome-count bound is the same
log-loss argument with a uniform score. The chain rule cancels the
matching joint entropies after reordering the observed coordinates.

## Exact source and use

| Original in project 03 | Reading declaration |
| --- | --- |
| [P.M90936 165–189, `w387988.w898504.w403676.w664001`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M90936.lean#L165-L189) | `conditionalEntropyLeOfRefinement` |
| [P.M46938 12–15, `w387988.w898504.w003576`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M46938.lean#L12-L15) | `FiniteEntropyLawsStatement` |
| [P.M90936 194–219, `w387988.w898504.w112242`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M90936.lean#L194-L219) | `finiteEntropyLaws` |

The proofs above are adapted, but the theorem statements are
definitionally equal to the original. The finite-distribution record
is the source's record from P.M77800. [P.M79585 366–371](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79585.lean#L366-L371)
uses the refinement inequality to replace the side observations and
sum by the finer observation. [P.M10633 48–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M10633.lean#L48-L51)
supplies the entire six-fact theorem to two conditional-copy entropy
bounds. Neither those bounds nor the published theorem is proved here.


## Replay with the companion chapter

The [one focused threshold check](CopyEntropyThreshold.md#replay) also
replays this law proof from the exact original
`P.M90936` declarations. It compares the full law proposition and
both the refinement lemma and public theorem types. In the actual
reading proof, both reach the merged conditional log-loss theorem;
the checker excludes the original law proof and its large architecture.
