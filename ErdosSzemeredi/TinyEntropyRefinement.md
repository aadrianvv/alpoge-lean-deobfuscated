# Pass from the labelled sum to a finer observation

Let the product observation be `(left label, right label, X + Y)`.
The premise on `W` says that two points of the product support with
the same `W` also have the same triple. It does not say that the two
observations are equal, or that the triple determines `W`.

The error bound for that triple is already proved in
`labelledSumEntropyContractsOfTinySides`. The finite entropy laws
supply two things for this final transfer:

1. Nonnegativity of the two side entropies, as required by the retained
   estimate.
2. Monotonicity under refinement, which bounds the residual entropy
   given `W` by the residual entropy given the triple.

The product of two probability laws is a probability law, so the
second fact applies to the actual product law. Transitivity now gives
the same `ε(H₁ + H₂)` bound for `W`. The strict entropy threshold
`H₁ + H₂ < exp(-21/ε)` and the range `0 < ε ≤ 1` are unchanged.

## Exact boundary

The reading theorem preserves the original **six-law hypothesis**,
not the two facts that would suffice for this proof. It is the
original tiny-entropy branch from those laws, not a proof of the laws,
the other entropy regime, or the full Erdős–Szemerédi argument.
It uses one original elementary product-probability fact from the
narrow `P.M96991` Edition module, not the original contraction
theorem or the original architecture module. The first downstream
application is `P.M10633` line 50, which supplies the laws using
`P.M90936`; that application is not imported here.

| Source | Reading proof |
| --- | --- |
| project-03 `P.M46938` 12–15, `w003576` | `TinyEntropyRefinementLaws`, the full six-law assumption |
| project-03 `P.M46938` 25–29, `w022230` | `TinyEntropyCopyBoundStatement` |
| project-03 `P.M46938` line 60, `w435369` | The assumption-to-conclusion type |
| project-03 `P.M79585` 366–371, `w180964` | `smallEntropySummandRecoveryFromLaws` |

The exact let-free archive definitions and both theorem bodies are
compiled in separate module trees. The checker compares the two
propositions and the endpoint type by `rfl`, audits standard axioms,
and checks that the new proof really uses the chapter's kernel, side
charges, averaging, absorption, and retained contraction.

```sh
lake env python3 ErdosSzemeredi/Replay/check_tiny_entropy_refinement.py --archive-dir "$ARCHIVE_DIR"
```

Offline `--archive-members-dir "$MEMBER_DIR"` checks the same five
archive members byte for byte without checking the full tarballs.
The extra member for this endpoint is `M46938.lean`; no extra Edition
module or whole architecture build is needed.
