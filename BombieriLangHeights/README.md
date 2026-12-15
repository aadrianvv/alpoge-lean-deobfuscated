# Two root bounds, one leading-term argument

For a root `x` of an integer polynomial of degree `n` with leading
coefficient `aₙ`, the leading term is minus the sum of the others. If
`v(x) > 1`, every lower power is bounded by `v(x)^(n-1)`. The shared
Lean proof makes the degree positive and cancels that common power.
When `v(x) ≤ 1`, only the bound on the leading coefficient is needed.

What changes between places is how the lower terms are added. The
ordinary triangle inequality adds their coefficient sizes; the statement
uses the full coefficient sum as its budget. The ultrametric inequality
takes a maximum, so a budget of one works when integers have absolute
value at most one. For example, with `2X - 3` the root `3/2` has 2-adic
absolute value two, but the leading coefficient has 2-adic absolute
value one half. Their product is exactly one.

[Project-09 P.M89418, lines 53–108](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-09/src/P/M89418.lean#L53-L108)
contains the two original proofs. In
[P.M37641, lines 9–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-09/src/P/M37641.lean#L9-L54),
they are applied at infinite and finite places; the product formula
removes the leading-coefficient factors from the resulting height
estimate. This packet checks the two local bounds, not that product
formula argument or the published height algorithm.

[CheckOneVariableRootBounds.lean](CheckOneVariableRootBounds.lean) checks
the full types against the [Edition declarations](../Edition/P/Arithmetic/R/RootAbsoluteValueBounds.lean#L59-L114),
checks their axioms, and rejects delegation to the original proof module.

## Narrow replay

With the repository's pinned Lean 4.34.1 and Mathlib cache available,
run from the repository root:

```sh
lake build +P.Arithmetic.R.RootAbsoluteValueBounds
tmp="$(mktemp -d)"
mkdir -p "$tmp/BombieriLangHeights"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/BombieriLangHeights/OneVariableRootBounds.olean" BombieriLangHeights/OneVariableRootBounds.lean
  run_lean BombieriLangHeights/CheckOneVariableRootBounds.lean
' sh "$tmp"
```

The teaching file has only Mathlib imports. The Edition build is only
for the exact comparison.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507065200) passed exact comparisons, standard axioms only, and the proof dependency audit.
