# Entropy pays for the prediction kernel's one-side tails

Fix a finite probability law, an outcome `X`, and an observation `Y`.
Write `m(b)` for the archive's chosen conditional mode at observation
`b`, and `u(b) = 1 - P(X = m(b) | Y = b)` for the remaining mass.
A fibre is **confident** when `u(b) ≤ δ`, and **diffuse** otherwise.
The [two-mode prediction kernel](TinyEntropyPrediction.lean) uses these
same two regimes on each side of the observed sum.

1. **A confident miss is expensive.** The observed outcome isn't the
   mode, so its score is at most the modal deficit `u(b)`, hence at
   most `δ`. With the original parametrization `δ = exp(-L)`, its
   log loss is at least `L`. Averaging gives
   `L · P(confident miss) ≤ H(X | Y)`.
2. **Even the mode is expensive on a diffuse fibre.** The true score
   is at most the modal score `1 - u(b)`, so its loss is at least
   `-log(1-u(b)) ≥ u(b) > δ`. Thus
   `δ · P(diffuse fibre) ≤ H(X | Y)`. There is no assumption `δ > 0`
   in the original statement or in this proof.
3. **The reserve charge is an exact error mass.** On a fibre, its
   mass times `u(b)` is its mass minus its modal mass. For a zero-mass
   fibre, both modal and nonmodal mass are zero; for a nonzero fibre
   the same equality follows by cancelling the denominator. The mean
   of `2u(b)` on confident fibres is therefore twice the confident-miss
   probability. Adding the fixed `log 3` charge gives
   `(2 + log 3) · P(confident miss)` exactly.

Zero-weight atoms are discarded before applying a logarithm identity.
The conditional score, chosen mode, and modal deficit have their exact
archived values, including the mode's tie and empty-image conventions.

## Exact source and scope

| Original in project 03 | Teaching declaration |
| --- | --- |
| P.M81364 12–13, `w460492` | `sideConditionalProb` |
| P.M81364 15–18, `w850790` | `sideConditionalMode` |
| P.M81364 20–21, `w782589` | `sideConditionalDeficit` |
| P.M79585 221–238, `w112648` | `confidentMissCostLeConditionalEntropy` |
| P.M79585 240–256, `w536440` | `diffuseFibreCostLeConditionalEntropy` |
| P.M79585 258–272, `w918050` | `confidentReserveChargeIsErrorCost` |

[P.M79585 320–330](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79585.lean#L320-L330)
defines the side charges `Fᵢ`, `Eᵢ`, and `Aᵢ` for the kernel's loss.
[Lines 347–352](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79585.lean#L347-L352)
apply these three laws to both sides. The laws are logically one-sided,
so their proof does not import the prediction kernel or require an
additive group. The product averaging, scalar absorption, and full
tiny-entropy contraction are not proved here.

The teaching proof reuses only the finite-distribution definitions and
elementary probability and entropy-expansion lemmas in P.M96991. It
does not import the original conditional mode or tiny-entropy proofs.

## Focused replay

Use the reading repository's pinned Lean 4.34.1 and Mathlib. With
[official MIT archives 4 and 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
in `ARCHIVE_DIR`:

```sh
python3 ErdosSzemeredi/Replay/check_tiny_entropy_side_charges.py --plan
lake env python3 ErdosSzemeredi/Replay/check_tiny_entropy_side_charges.py --archive-dir "$ARCHIVE_DIR"
```

For an offline replay, `--archive-members-dir DIR` instead checks the
four exact original files `M16015.lean`, `M77800.lean`, `M81364.lean`,
and `M79585.lean`. This mode checks the individual member digests, not
the whole tarballs. In either mode the driver checks the unchanged
finite-distribution structure and replays the original low definitions
and proofs verbatim in a temporary archive comparison module.

The checker compares three definition values and three theorem types,
guards against archived or reversible proof reuse, and checks standard
axioms. The one narrow Lake target has four actual Edition modules.
The broad original conditional-mode architecture and full 920-module
tiny-entropy closure are not built. This nested check is outside the
stock ErdosSzemeredi example receipt.
