# Product events and their largest slice

Fixing the second coordinate of an event leaves a slice in the first space. Grouping by that coordinate writes the full event's weight as a sum of the slice weights, weighted by the second distribution. If the second distribution is a probability distribution, the sum is an average. Choose a largest slice and bound the whole average by it. This avoids the archive's contradiction argument that would force all second-coordinate weights to vanish.

## Source and use

| Original project-03 `P.M07784` declaration | Teaching declaration |
| --- | --- |
| `w530038`, lines 13–21 | `ErdosSzemerediTeaching.productEventProbabilityBySecondSlices` |
| `w145292`, lines 23–45 | `ErdosSzemerediTeaching.existsSecondSliceAtLeastThreshold` |

This adapts both proofs from the Alpöge–Anonymous–Claude [MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz), member `Arithmetic/project-03/src/P/M07784.lean`, SHA-256 `2388df5097786b452d297ece03c7deca4bdde1f2363107839a5674491a63ef27`. Both archive and member matched the inventory. See the [reversible mirror](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/80f4766ffc0deee06cde9c16909a3d9acee3ea43/Edition/P/Consequences/P/ProductProbabilitySliceSelection.lean#L18-L50). The only teaching import is the mirror of `P.M77800`; its archive imports `P.M81064` and `P.M51105` are Mathlib-only. There is no dependency on another teaching packet.

In `P.M38984` 108–120, the first theorem gives both product marginals by taking events that depend on just one coordinate. The proof route is `Statements.ErdosSzemerediProved → P.M05309 → P.M81953 → P.M99423 → P.M38984 → P.M07784`. The second theorem is the companion finite-average argument, not a call used in that direct importer.

The public collision screen used main `80f4766ffc0deee06cde9c16909a3d9acee3ea43`. Neither open PR #133 nor #136 nor any open passage claim matched this source. No existing teaching entry appeared in the progress or verification ledgers.

## Replay

From the checkout with pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
(
set -eu
packet=/absolute/path/to/erdos-product-slices-recovery
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
lake build +P.Consequences.P.ProductProbabilitySliceSelection
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/ErdosSzemeredi"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd "$2"
  lean -o "$1/ErdosSzemeredi/ProductProbabilitySlices.olean" ErdosSzemeredi/ProductProbabilitySlices.lean
  lean ErdosSzemeredi/CheckProductProbabilitySlices.lean
' sh "$out" "$packet"
)
```

The checker compares both complete types by `rfl`, scans the import and declaration dependencies for reversible proof reuse, and enforces the standard axiom allowlist.

A focused replay passed on cached Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, using separate imports with exact relevant definitions and unchanged comparison declarations. All four proofs (teaching and reversible) report `propext`, `Classical.choice`, and `Quot.sound` only. The repository's pinned `v4.34.1` normal-import replay remains open.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49509710367) passed exact comparisons, standard axioms only, and the proof dependency audit.
