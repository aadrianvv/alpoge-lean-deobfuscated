# From a two-mode score to averaged charges

The kernel only bounds the loss of a single prediction. The useful next
step is to take the product distribution seriously: use that score to
predict the left summand `X` after seeing `(U,V,X+Y)`, where `U,V`
are the two original labels. All three observed coordinates are needed
to specify the same prediction throughout the fibre.

The kernel gives a nonnegative subprobability score at each
observation. Where the product weight is positive, both side weights
are positive, so the two actual conditional point probabilities are
positive too. These are precisely the inputs to
`conditionalEntropyLeExpectedLogLoss`. For a zero-weight product
sample the weighted inequality is `0 ≤ 0`; no positivity is
inferred there.

Write `Fᵢ` for the diffuse-fibre indicator, `ℓᵢ` for the actual
side log loss, `Eᵢ` for the confident-miss indicator, and `Aᵢ` for
the reserve charge. The pointwise kernel gives

```text
F₁ ℓ₂ + ℓ₁ F₂ + A₁ + A₂ + 2 ℓ₁ E₂.
```

The real averaging does not identify a conditional law of the pair as
a product after observing the sum. Instead it averages this already
proved pointwise upper bound under the original independent product
law. Thus the cross charges factor, while averaging a single-side
charge over the other law leaves it unchanged.

The conclusion still displays these five means. The separate side
and scalar parts of the tiny-entropy chapter explain how to pay for
them. Here the cutoff hypothesis is only `δ ≤ 1 / 4`; no hypothesis
on `ε`, tiny entropies, positive `δ`, or refinement of the observation
has been inserted.

## Source map

| Source | Reading proof |
| --- | --- |
| project-03 `P.M79585` 12–19, `w038500` | `independentProductIsProbability` |
| project-03 `P.M79585` 21–26, `w749618` | `independentProductAverage` |
| project-03 `P.M79585` 200–215, `w841149` | `fiveChargesAverageOverIndependentPair` |
| project-03 `P.M81364` 24–42, 56–72, 82–87 | Side-score admissibility, positive actual side scores, off-mode cap |
| project-03 `P.M79585` 299–319, local proof inside `w647240` | Instantiate conditional log loss on both labels and the sum |
| project-03 `P.M79585` 320–331, local quantities | Diffuse indicators, side losses, confident misses and reserve charges |
| project-03 `P.M79585` 332–346, local proof inside `w647240` | `labelledSumEntropyLeFiveAveragedCharges`: apply the pointwise kernel, then factor the five means |

The second comparison is the type of the original local bound once
line 346 has separated the five means. It is not the type of
`w647240` itself. The replay shows its original proof prefix through
that tactic and closes the split-off local statement by substitutions;
it does not copy the theorem's calibration or arithmetic suffix.
The original reference uses `P.M16015` 51–99 for log loss; the teaching
proof uses the already checked fibrewise `P.M96991` version in
`ConditionalCrossEntropy.lean`. The two sides are compiled as separate
modules. Both type comparisons use `rfl`; the checker audits origins,
standard axioms, and the actual teaching proof dependencies.

Replay from the repository root with its pinned Lean and Mathlib:

```sh
lake env python3 ErdosSzemeredi/Replay/check_tiny_entropy_product_average.py --archive-dir "$ARCHIVE_DIR"
```

`ARCHIVE_DIR` must contain the official part 4 and 5 archives. For an
offline replay, `--archive-members-dir "$MEMBER_DIR"` verifies the
same four original Lean members byte for byte without checking the
whole tarballs. The only Edition build target is
`P.Consequences.C.ConditionalEntropyCrossEntropyBound`; this does
not build the original small-entropy theorem or its architecture.
