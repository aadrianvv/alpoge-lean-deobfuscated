# Close the estimate for the labelled sum

The averaged predictor yields five charges involving the two
side entropies `H₁,H₂`, the masses `q₁,q₂` of diffuse observations,
and the masses `p₁,p₂` of confident misses:

```text
q₁ H₂ + H₁ q₂ + (2 + log 3)(p₁ + p₂) + 2 H₁ p₂.
```

The cutoff does two jobs. Choose `L = 7/ε` and `δ = exp(-L)`. The
elementary inequality `exp(-t) ≤ 1/t` for positive `t` gives
`δ ≤ 1/4` (as `L ≥ 7)) and `δ² ≤ ε/14`. Meanwhile
`δ³ = exp(-21/ε)` converts exactly the archived strict entropy
threshold. There is no separate smallness or positivity assumption
on the probabilities of confident misses.

Next, the actual observed log-loss mean is each side entropy, and the
mean reserve charge is `(2 + log 3) pᵢ`. The two one-side cost bounds
give `L pᵢ ≤ Hᵢ` and `δ qᵢ ≤ Hᵢ`. The previously proved scalar budget
applies once the five averaged charges have these names. In particular
the extra term stays `2 H₁ p₂`; it is not symmetrized.

With independent probability laws, `0 < ε ≤ 1`, both side entropies
nonnegative, and `H₁ + H₂ < exp(-21/ε)`, the conclusion is

```text
H(X | left label, right label, X + Y) ≤ ε (H₁ + H₂).
```

This is the exact retained **product** estimate of `P.M79585`
`w647240`. It does not cover an arbitrary refinement `W`. The public
`w180964` uses entropy-law monotonicity on the product law to pass
from this observation to any such `W` and uses entropy nonnegativity
on each side. That transfer and the other copy-entropy regime are
outside this proof.

## Source map

| Source | Reading proof |
| --- | --- |
| project-03 `P.M79585` 41–43, `w214101` | `expNegLeReciprocal` |
| project-03 `P.M79585` 282–298, calibration in `w647240` | `tinyEntropyCutoffOfEpsilon` |
| project-03 `P.M79585` 353–354; `P.M16015` 38–49, `w009734` | Side entropy as observed log-loss mean |
| project-03 `P.M79585` 355–358 | Nonnegative confident-miss means |
| project-03 `P.M79585` 276–364, `w647240` | `labelledSumEntropyContractsOfTinySides`, composing the verified product average, one-side costs and scalar absorption |
| project-03 `P.M79585` 366–371; `P.M46938` 12–15, 25–29, 60 | Boundary: original refinement transfer, not included |

The archive comparison compiles original `w647240` verbatim with only
the original finite-distribution definitions and low support proofs it
actually needs. The original architecture is not needed to state or
prove this private estimate. The checker compares its exact type by
`rfl`, checks both proofs' axioms, and requires the teaching proof to
reach the actual product average, side charges, and scalar budget.

```sh
lake env python3 ErdosSzemeredi/Replay/check_tiny_entropy_contraction.py --archive-dir "$ARCHIVE_DIR"
```

Use the official part 4 and 5 archives, or pass
`--archive-members-dir "$MEMBER_DIR"` to check the four exact original
members without verifying the full tarballs. No new Edition build
target is required beyond the one used by the side and product proofs.
