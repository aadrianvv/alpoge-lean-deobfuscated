# One copy-disagreement threshold from two entropy regimes

Let `S` be the sum of the two side conditional entropies and let
`τ = exp(-21/ε)`. For `0 < ε ≤ 1`, set

```text
κ = ε² exp(-22/ε) / 100.
```

The observation `W` determines both labels and the sum on the support
of the product law. If the probability of left-summand disagreement
between two conditional copies given `W` is at most `κ`, we want the
residual left-summand entropy given `W` to be at most `εS`.

- **If `S < τ`**, use the tiny-entropy estimate. It needs no
  copy-disagreement bound in this case.
- **If `τ ≤ S`**, use the copy-disagreement predictor. Its entropy
  bound has an additive cost `κ(1 - log κ) + κ log 2` and a tail
  cost `sqrt κ · S`. Expanding `log κ` and comparing the
  exponential cutoffs bounds the additive cost by `ετ/2 ≤ εS/2`.
  The quadratic prefactor gives `sqrt κ ≤ ε/2`, so the tail also
  costs at most `εS/2`.

Both branches take the already proved six finite-entropy laws.
The main threshold theorem applies those real proofs; it does not
assume either branch as an extra hypothesis.

The first use downstream takes a dyadic disagreement cap. When
`s : ℕ`, `ε ≤ 1`, and `1 ≤ εs`, split the 50 dyadic powers per
step into 32 for the exponential factor and 18 for the quadratic
prefactor. Thus `2^(-50s) ≤ κ`, and decreasing the permitted
disagreement cap preserves the entropy bound.

## Source map

| Project-03 archive source | Reading declaration |
| --- | --- |
| `P.M46938` 17–21, `w652399` | `CopyEntropyContractionAt` |
| `P.M64160` 12, `w761328` | `ExplicitDyadicCopyEntropyContraction` |
| `P.M10633` 13–46, `w261663` | `copyPredictionErrorLeHalfTinyBudget` |
| `P.M10633` 48–79, `w862531` | `copyEntropyContractsAtExponentialThreshold` |
| `P.M10633` 82–84, `w635014` | `copyEntropyContractsAtSmallerCap` |
| `P.M10633` 86–122, `w333274` | `dyadicCapLeExponentialThreshold` |
| `P.M10633` 124–131, `w388857` | `copyEntropyContractsAtDyadicThreshold` |

The exact use is `P.M05309` 20–22: the explicit dyadic threshold is
the first argument of the three-set estimate used by the effective
height proof. Its other inputs and the height result are not translated
here.

## Replay

The teaching proof uses [the tiny-entropy branch](TinyEntropy.md),
[finite entropy laws](ConditionalEntropyLaws.md), and
[the rare-copy-disagreement estimate](CopyDisagreementEntropy.md).
The archive comparison shares the exact finite distribution type and
elaborates the original three prerequisites and threshold proofs in a
separate projected archive module. This avoids building the full
sum–product architecture. The focused checker compares the laws and refinement, the copy-disagreement
bound, both headline threshold theorem types, and the intermediate
original types in one run. It audits the previously proved chapters as
actual dependencies, not additional assumptions of the threshold.

```sh
lake env python3 ErdosSzemeredi/Replay/check_copy_entropy_threshold.py --archive-dir "$ARCHIVE_DIR"
```

Use the official arithmetic archive parts 4 and 5, or
`--archive-members-dir "$MEMBER_DIR"` for the twelve exact original
member files. The latter checks individual source bytes, not full
tarballs. No stock example record is added.
