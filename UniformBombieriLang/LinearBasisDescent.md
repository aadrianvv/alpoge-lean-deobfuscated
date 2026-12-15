# Why finite-extension coordinates can be padded with zeros

Let `K` be an intermediate field between the base field `Ω` and the
ambient field `k`, with rank at most `d` over `Ω`. Choose a basis of
the actual rank `r`. A `K`-valued tuple of length `N` lifts to an
`Ω`-valued tuple of length `N*d`: use one block per coordinate, put
its `r` basis coefficients in the first slots, and put zero in the
remaining slots.

The decoder is a **single** `k`-linear map on all the blocks, chosen
before the tuple. It ignores the padding and sums the basis vectors
with the supplied coefficients. For instance, for the basis
`(1, √2)` of `ℚ(√2)` over `ℚ` inside `ℝ`, a width-three block
`(3,5,0)` decodes to `3+5√2`.

[Project-04 P.M93769, lines 61–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L61-L71)
is the exact decoder lemma. The cover argument at
[lines 111–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L111-L120)
uses the lift to bring a `K`-point into range of a cover over `Ω`.
This packet supplies only the lift and decoder. It does not construct
the cover, control the equations of the image closure, or give a
computable procedure for selecting the basis.

[CheckLinearBasisDescent.lean](CheckLinearBasisDescent.lean) checks
the complete type against the [Edition declaration](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L67-L77),
checks the axioms, and rejects delegation to the original proof module.

## Narrow replay

With the repository's pinned Lean 4.34.1 Mathlib cache available,
run from the repository root:

```sh
lake build +P.UniformPoints.C.CutOutSetsDescentAndProjection
tmp="$(mktemp -d)"
mkdir -p "$tmp/UniformBombieriLang"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/UniformBombieriLang/LinearBasisDescent.olean" UniformBombieriLang/LinearBasisDescent.lean
  run_lean UniformBombieriLang/CheckLinearBasisDescent.lean
' sh "$tmp"
```

The lifting proof itself imports only Mathlib and does not depend on
the other UniformBombieriLang teaching examples.
