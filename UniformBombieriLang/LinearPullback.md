# Linear pullback of equations at a generic tuple

A linear map `f` pulls each target variable back to a linear
combination of source variables. A monomial of degree `d` is a
product of `d` variable factors, so the resulting polynomial has
degree at most `d`. The bound can be strict: pulling `X₀-X₁`
back along `t ↦ (t,t)` gives zero.

The separate evaluation identity is `(u P)(x) = P(f x)`, where `u`
is the polynomial pullback. This is what makes it useful after the
[generic-tuple construction](README.md). If `η` has the exact equations
of a family `Z`, then `(u P)(η)=0` means that `u P) vanishes on all
of `Z`, or equivalently that `P` vanishes on `f(Z)`.
The example at the end of [the checker](CheckLinearPullback.lean)
verifies this step using both teaching proofs.

[Project-04 P.M93769, lines 19–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L19-L27)
is the exact linear pullback declaration. The proof at
[lines 29–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L29-L41)
uses it with the generic tuple to compare vanishing relations.
This packet proves the pullback and checks that relation comparison,
not the subsequent residue-field transport or the full counting theorem.

[CheckLinearPullback.lean](CheckLinearPullback.lean) checks the full
type against the [Edition declaration](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L25-L33),
checks the axioms, and rejects delegation to the original proof module.

## Narrow replay

With the repository's pinned Lean 4.34.1 and Mathlib cache available,
run from the repository root:

```sh
lake build +P.UniformPoints.C.CutOutSetsDescentAndProjection
tmp="$(mktemp -d)"
mkdir -p "$tmp/UniformBombieriLang"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/UniformBombieriLang/GenericTuple.olean" UniformBombieriLang/GenericTuple.lean
  run_lean -o "$1/UniformBombieriLang/LinearPullback.olean" UniformBombieriLang/LinearPullback.lean
  run_lean UniformBombieriLang/CheckLinearPullback.lean
' sh "$tmp"
```

The two teaching proofs import no Edition modules. The Edition build
is only for the exact comparison.
