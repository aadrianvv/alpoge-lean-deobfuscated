# Integer entropy from a first absolute moment

For an integer-valued variable `J` with first absolute moment `M`, the archive bounds its entropy by `3 + log(1 + M)`. Take a geometric comparison law with ratio `r = (M + 1)/(M + 2)` and weight `r ^ |j| / (2 * (M + 2))` at each integer `j`. A geometric series on each sign bounds the total comparison weight by one. Use the teaching conditional cross-entropy theorem at a constant observation to bound ordinary entropy by log loss. The expected loss is `log (2 * (M + 2)) + M * log (1/r)`: the decay term is at most one, and `log 4 ≤ 2` controls the normalizer.

## Exact source and downstream use

- Published archive, project-03 `P.M05842` 58–127, `w701199`: `ErdosSzemerediTeaching.integerEntropyLeLogFirstMoment`. The two-sign geometric estimate at 14–36 (`w779051`) is an adapted private helper. The constant-observation identity is a new private step, not an original declaration.
- [MIT archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz): `Arithmetic/project-03/src/P/M05842.lean`, SHA-256 `7bd50149149bf3416c15bb16b258fa60ec1d85829f9e9d14e5ca9736e0bd8fab`. The archive and member matched the pinned inventory. See the [reversible proof](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/70d2804839cd0eed0285de06e81f340d50ce419f/Edition/P/Consequences/I/IntegerEntropyFirstMomentBound.lean#L63-L132).
- `P.M65215` 189–200 applies this bound to the integer quotient of a centered valuation by a positive scale. The moment estimate at 221 onward then controls the entropy of the associated residue label. This teaches the conversion from a moment to an entropy bound, not the surrounding residue estimates or the sum-product result.
- The teaching file imports the prior `ErdosSzemeredi.ConditionalCrossEntropy` module, which uses the exact `P.M77800` definitions. The archive dependency closure of the teaching proof therefore remains `P.M77800`, `P.M81064`, and `P.M51105`. The original `P.M05842` mirror is needed only for statement comparison. The checker also requires a real dependency on the teaching cross-entropy theorem.

## Combined replay with the preceding cross-entropy packet

Overlay these files and the preceding entropy packet into the same local `ErdosSzemeredi/` directory, without changing the root Lake configuration. From the reading-edition checkout with pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
(
set -eu
packet=/absolute/path/to/the/combined/entropy-packet
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
lake build +P.Consequences.I.IntegerEntropyFirstMomentBound
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/ErdosSzemeredi"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd "$2"
  for name in ConditionalCrossEntropy IntegerEntropyFirstMoment; do
    lean -o "$1/ErdosSzemeredi/$name.olean" "ErdosSzemeredi/$name.lean"
  done
  lean ErdosSzemeredi/CheckIntegerEntropyFirstMoment.lean
' sh "$out" "$packet"
)
```

A focused replay passed on cached Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. It used exact relevant definition bodies and unchanged comparison declarations with focused Mathlib imports. The complete type matched by `rfl`; the dependency check required the teaching cross-entropy theorem and rejected the original proof modules. Both the teaching and reversible theorems use exactly `propext`, `Classical.choice`, and `Quot.sound`. 

Upstream main was `70d2804839cd0eed0285de06e81f340d50ce419f` when this continuation began. No matching passage claim, open PR, or checked teaching entry was found. This is a fragment, not a whole-module translation.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507017756) passed exact comparisons, standard axioms only, and the proof dependency audit.
