# Greedy coloring of permutation moves

Given permutations `π k` of a finite set `X`, join distinct points
`x` and `π k x`. When adding a vertex `v` to the colored set, its
potential neighbors are `π k v` and `(π k)⁻¹ v`, at most two per
permutation. Discard neighbors not yet colored. Since the remaining
labels cannot use all the colors, choose a color outside their image.
Only edges incident to `v` need to be checked after the update.

Original mathematics: Levent Alpöge, Anonymous and Claude.

| Archive | Reversible Edition | Adapted theorem |
|---|---|---|
| [Q.M05996, 30–48][archive], `w300727`, project 03 copy | [PermutationLiftsAndCountingEstimates, 35–53][reading], `FiniteConstructions.exists_balanced_pair_coloring` | `PermutationColoringTeaching.properlyColorPermutationMoves` |

The rewrite counts forbidden colors directly and separates the three
cases in the extension: outgoing edge from the new vertex, incoming
edge to it, and edge with two old endpoints. The strict lower bound on
the number of colors and the exclusion of fixed points are unchanged.

[The archive uses the coloring at P.M07105, line 156][use] when
normalizing a permutation lift. That application and the rest of
Q.M05996 are outside this packet. The zeros-project variant of the
source is not the declaration compared here.

## Exact replay on the pinned checkout

Use the repository's Lean 4.34.1 toolchain and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The original source cone
contains seven Edition modules including the target, with no umbrella
Mathlib import. From the checkout root:

```sh
# Skip the cache command if these Mathlib oleans are already present.
lake exe cache get Mathlib.Algebra.Order.Chebyshev Mathlib.Data.Nat.Nth \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.LinearAlgebra.Matrix.Rank \
  Mathlib.Data.ZMod.Basic Mathlib.Analysis.SpecificLimits.Basic \
  Mathlib.Topology.Order.Compact Mathlib.Tactic.LinearCombination \
  Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Sum Mathlib.Logic.Function.Basic
lake build '+Q.AdditionalResults.P.PermutationLiftsAndCountingEstimates:olean'

lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/PermutationColoring"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/PermutationColoring/Greedy.olean" \
  PermutationColoring/Greedy.lean
lean -DwarningAsError=true PermutationColoring/CheckGreedy.lean
SH
```

The checker compares the actual Edition theorem to the adapter
up to binder names, preserving implicit and instance binders, and checks
both axiom sets. It rejects a transitive dependency on the original
source module in the adapted proof. The proof file itself imports only
Mathlib; the module-level audit is a separate check.

A bounded Lean 4.35.0 fixture compiled the unchanged archive theorem
body with its relevant section variables, matched the adapted type with
warnings as errors, and reported only `propext`, `Classical.choice`
and `Quot.sound` on both sides. This is not the pinned Edition
comparison.

[archive]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/Q/M05996.lean#L30-L48
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/511ca9061e42943a7538ea9880dfafc77842ef62/Edition/Q/AdditionalResults/P/PermutationLiftsAndCountingEstimates.lean#L35-L53
[use]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M07105.lean#L156
