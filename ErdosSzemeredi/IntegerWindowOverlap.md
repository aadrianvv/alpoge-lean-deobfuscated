# How many windows can cover an integer?

A point `Z` belongs to the half-open window `(a + j, a + j + r]` exactly when `j` is in the integer interval `[Z - a - r, Z - a)`. The teaching proof casts the eligible starting indices to integers and bounds their number by the cardinality `r` of that interval. It uses no positivity assumption on `r`, no assumption on the sign of `a` or `Z`, and no natural-number subtraction.

## Source and use

`ErdosSzemerediTeaching.integerWindowOverlapCardLe` adapts project-03 `P.M09204` lines 9–19, `v133787`, the file's only theorem. The Alpöge–Anonymous–Claude source is the [MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz) member `Arithmetic/project-03/src/P/M09204.lean`, SHA-256 `14bce86719e798de76e27d8cb5a0e69b41a6c7befbc2b9435f93e344d70ac4e9`. The archive and member matched the pinned inventory. See the [reversible mirror](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/6ce479b4741d0785243f6124d3c895abd77f7fab/Edition/P/Consequences/I/IntegerWindowOverlapCount.lean#L14-L24). The teaching proof imports only `Mathlib.Data.Int.Interval`, with no Edition or teaching dependencies.

`P.M30902` 117–132 applies the count at both `Z ω` and `Z ω + r` to control how often an outcome can appear across the window events before the noisy threshold entropy estimate. The archive dependency route is `Statements.ErdosSzemerediProved → P.M05309 → P.M65296 → P.M42734 → P.M30902 → P.M09204`. This packet does not translate the entropy estimate itself.

The public collision screen used main `6ce479b4741d0785243f6124d3c895abd77f7fab`. No open claim, PR, or checked teaching entry matched `P.M09204`. The superficially similar #134 concerns a different theorem, `P.M10770`, on finding a crowded window rather than bounding overlap multiplicity.

## Replay

From the checkout with pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
(
set -eu
packet=/absolute/path/to/erdos-window-overlap-recovery
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
lake build +P.Consequences.I.IntegerWindowOverlapCount
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/ErdosSzemeredi"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd "$2"
  lean -o "$1/ErdosSzemeredi/IntegerWindowOverlap.olean" ErdosSzemeredi/IntegerWindowOverlap.lean
  lean ErdosSzemeredi/CheckIntegerWindowOverlap.lean
' sh "$out" "$packet"
)
```

The checker compares the complete type by `rfl`, rejects reversible proof reuse through the import or constant dependency closure, and enforces the standard axiom allowlist. A focused replay passed on cached Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, with the exact original comparison declaration and focused Mathlib imports. Both proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. Pinned normal-import replay remains open.
