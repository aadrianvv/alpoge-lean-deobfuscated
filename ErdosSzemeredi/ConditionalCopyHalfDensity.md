# How half-density controls a tagged conditional-copy event

Take conditional copies of a uniform distribution on `A × B × C`. The observation sees only the first two coordinates, so the two tags from `C` are free once a compatible base pair is fixed, and every tag pair has the same weight. If at least half the tags are admissible at every good first base point, then the mass of the base event on good points is at most twice the mass of the base event with an admissible first tag. No nonemptiness or strictly positive weight is assumed.

## Source and use

| Original project-03 `P.M48111` declaration | Teaching declaration |
| --- | --- |
| `w717247`, lines 13–33 | `ErdosSzemerediTeaching.sumOverTaggedConditionalCopies` |
| `w628330`, lines 35–67 | `ErdosSzemerediTeaching.copyProbabilityLeTwiceOfHalfDenseTags` |

This adapts both proofs from the Alpöge–Anonymous–Claude [MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz), member `Arithmetic/project-03/src/P/M48111.lean`, SHA-256 `ac630937f40f995f38268cf01616a3df9a8abe2436da5facfbdb5cfe932f749b`. Both archive and member matched the pinned inventory. See the [reversible mirror](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/43d66ee55c827e44c86c4b5deaee88eea81790be/Edition/P/Consequences/C/ConditionalCopyFibreCounting.lean#L18-L72). The sole teaching import is the mirror of `P.M77800`; its only archive imports are the Mathlib-only `P.M81064` and `P.M51105`. There is no dependency on another teaching packet.

The reindexing writes one bijection between tagged pairs and compatible base pairs with two tags. In each row, summing over the *second* tag gives the common factor `|C|` times the pair weight. Restricting the first tag replaces `|C|` by the admissible count. The proof compares those two counts before summing over the base pair. It does not divide by `|C|`.

In `P.M44599` 72–80, the source uses the bound to retain separation outside a local valuation subgroup while asking for enough representations in the first copy's product fibre. The archive dependency route is `Statements.ErdosSzemerediProved → P.M05309 → P.M81953 → P.M44599 → P.M48111`. This packet does not translate the separation theorem or the sum-product bound.

The public collision screen used main `43d66ee55c827e44c86c4b5deaee88eea81790be` after #130 merged. That PR covers `P.M90108` and `P.M96991`, not this module. The open Euler-product PR #131 and the active arithmetic claims did not match; the progress and verification ledgers had no matching teaching entry.

## Replay

From the reading-edition checkout with pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
(
set -eu
packet=/absolute/path/to/erdos-half-density-recovery
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
lake build +P.Consequences.C.ConditionalCopyFibreCounting
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/ErdosSzemeredi"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd "$2"
  lean -o "$1/ErdosSzemeredi/ConditionalCopyHalfDensity.olean" ErdosSzemeredi/ConditionalCopyHalfDensity.lean
  lean ErdosSzemeredi/CheckConditionalCopyHalfDensity.lean
' sh "$out" "$packet"
)
```

The checker compares both complete types by `rfl`, rejects reversible proof reuse through either imports or constants, and enforces the standard axiom allowlist.

A focused replay passed on cached Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. It used separate imported modules with the exact relevant definitions and the unchanged original comparison declarations. All four proofs (teaching and reversible) report `propext`, `Classical.choice`, and `Quot.sound` only. The repository's pinned `v4.34.1` normal-import replay remains open.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507631049) passed exact comparisons, standard axioms only, and the proof dependency audit.
