# Tiny entropy: predict the summand, then refine the observation

When both side laws are concentrated, the observed sum tells whether
their two usual values can occur together. That decides how many
candidates for the left summand need reserved prediction mass.
Averaging the resulting log loss gives the contraction, and refining
the observation can only reduce the residual entropy.

## 1. Reserve mass where the candidates actually are

[Prediction kernel](TinyEntropyPrediction.md). If a side has a large
tail, use the other side's law, reflected by the sum when needed. If
both sides are confident and their modes add up to the observed sum,
reserve `1 - (u + v)` at the compatible mode. Otherwise reserve a
third at each of two distinct candidates and leave a third for the
fallback. The kernel checks nonnegativity, finite total mass at most
one, positivity at a realized positive-weight outcome, and the
pointwise log-loss inequality.

## 2. Average under the original independent law

[Product average](TinyEntropyProductAverage.md). Apply the kernel as a
score for the left summand after observing both labels and the sum.
Conditional entropy is bounded by the score's expected log loss. The
five pointwise charges factor when they are averaged under the original
independent law. This does **not** assert independence after
conditioning on the sum.

## 3. Pay the side charges and absorb the budget

[Side charges](TinyEntropySideCharges.md). Let `qᵢ` be the diffuse-fibre
mass, `pᵢ` the confident-miss mass, and `Hᵢ` the side conditional
entropy. The side laws give `δ qᵢ ≤ Hᵢ`, `L pᵢ ≤ Hᵢ` for
`δ = exp(-L)`, and exact reserve cost `(2 + log 3) pᵢ`. Zero-mass
fibres do not require a separate positivity assumption.

[Scalar budget](TinyEntropyBudget.lean). The four kinds of mass and
entropy enter the same five charges as in the archive:

```text
q₁ H₂ + H₁ q₂ + (2 + log 3) p₁ + (2 + log 3) p₂ + 2 H₁ p₂.
```

[Labelled-sum contraction](TinyEntropyContraction.md). Choosing
`L = 7/ε` and `δ = exp(-L)` gives `δ² ≤ ε/14` and
`δ³ = exp(-21/ε)`. The scalar bound applies once the observed
side log-loss means are identified with `H₁,H₂`. The last,
asymmetric cross-charge remains `2 H₁ p₂`.

## 4. Pass to the finer observation

[Refinement endpoint](TinyEntropyRefinement.md). If `W` determines
the labels and sum on the product support, conditioning on `W`
leaves at most as much entropy. With the original entropy-law
hypothesis, `0 < ε ≤ 1`, and `H₁ + H₂ < exp(-21/ε)`, the endpoint is

```text
H(X | W) ≤ ε (H₁ + H₂).
```

This is the exact original *tiny-entropy branch*, `P.M79585 w180964`.
Its six-law premise is retained. The other entropy regime, the proof
of the entropy laws, and the full Erdős–Szemerédi argument are not
included in this chapter.

## Archive comparisons

| Project-03 source | Checked passage |
| --- | --- |
| `P.M79585` 45–168 | Exact score value and four kernel facts |
| `P.M79585` 221–272, with `P.M81364` 12–21 | Three side charges and exact conditional-law values |
| `P.M79585` 172–192 | Exact scalar absorption |
| `P.M79585` 200–215 and 299–346 | Product factorization and the local average bound |
| `P.M79585` 276–364 | Exact retained contraction for the two labels and sum |
| `P.M46938` 12–15, 25–29, 60 and `P.M79585` 366–371 | Exact two propositions and original public branch type |

Run the following checks separately in the repository's pinned
environment. Each driver creates its own archive projection and
temporary Lean module tree.

```sh
for check in prediction side_charges budget product_average contraction refinement; do
  lake env python3 "ErdosSzemeredi/Replay/check_tiny_entropy_${check}.py" --archive-dir "$ARCHIVE_DIR"
done
```

Use the official arithmetic archive parts 4 and 5. For replay from
exact original member files, the prediction and budget drivers use
`--archive-member` with `M79585.lean`; the other drivers use
`--archive-members-dir`. That mode verifies member bytes, not the
whole tarballs. The only required Edition build target beyond the
Mathlib-only kernel and budget is the narrow conditional log-loss
target. The stock example fingerprint is not changed by these
focused comparisons.
