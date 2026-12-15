# Why a complex line gives a quarter of the Hessian trace

Suppose `ψ(y+s·v) - Re h(s)` has a quadratic lower bound at `s=0`,
where `h` is holomorphic near zero, with coefficient `κ` and an allowed
cubic error. For any smaller coefficient `κ′`, that cubic error is
absorbed by the gap `κ - κ′` near zero. We can then restrict the
inequality to either real axis of the complex parameter.

On `s=t`, subtract `κ′t²` and apply the one-variable second derivative
test at a local minimum. This bounds `2κ′` by the Hessian along `v`,
minus `Re h″(0)`. On `s=it` the real direction is `i·v`, but the
holomorphic second derivative changes sign because `i²=-1`. Adding the
two inequalities leaves `4κ′` bounded by the trace of the Hessian
pulled back to the complex parameter. Let `κ′` increase to `κ`.

For example, take `ψ(z)=3|z|²+2 Re(z²)`, `h(z)=2z²`, `y=0`, and
`v=1`. Here `κ=3`. The two directional second derivatives of `ψ` are
10 and 2, despite the perfectly radial difference `ψ-Re h`. The
quarter-trace bound gives exactly `(10+2)/4=3`.

[Project-01 P.M33254, lines 56–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M33254.lean#L56-L72)
is the original local bound. Its caller at
[lines 74–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M33254.lean#L74-L95)
absorbs a nonvanishing analytic factor into the holomorphic term by
using its local logarithm. This packet checks only the local bound,
not that application or the global argument.

[Check.lean](Check.lean) checks the full type against the
[Edition declaration](../Edition/P/Hypersurfaces/C/ComplexLineHessianEstimates.lean#L61-L77),
checks the axioms, and rejects delegation to the original proof module.

## Narrow replay

With the repository's pinned Lean 4.34.1 and Mathlib cache available,
run from the repository root:

```sh
lake build +P.Hypersurfaces.C.ComplexLineHessianEstimates
tmp="$(mktemp -d)"
mkdir -p "$tmp/ComplexLineHessian"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/ComplexLineHessian/TwoDirections.olean" ComplexLineHessian/TwoDirections.lean
  run_lean ComplexLineHessian/Check.lean
' sh "$tmp"
```

The teaching file imports only the Mathlib modules it needs. The
original module also has no other Edition dependencies.
