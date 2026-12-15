# Compute the cubic discriminant coefficient

[P.M83133, line 9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M83133.lean#L9)
defines the coefficient as $C(n,d)=2d^3$, independent of the generator
count $n$. [P.M59839, lines 14–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M59839.lean#L14-L17)
proves that this coefficient is computable.

The rewrite first works with the degree alone: square it, multiply by
the degree, then double. Each step is primitive recursive. Only at the
end does it project the degree from the original pair of inputs. At
degree 3 the output is 54, regardless of the generator count.

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `P.M83133.w645293`, 9 | `cubicDegreeBound` | `cubicDiscriminantCoefficient` |
| `P.M59839.w076162`, 14–17 | `cube_bound_computable` (private) | `computableCubicDiscriminantCoefficient` |

This is only the computation of the coefficient. The proof that it
bounds the log discriminant by the height of a generating tuple is
[P.M36681, lines 400–494](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L400-L494)
and is not imported or proved here. The original specialization uses
both validity and computability; the two should not be conflated.

## Comparison

The checker imports the original definition and compares its value by
reflexivity. It replays the
[unchanged private computability proof](../Edition/P/Roth/C/ComputableSkolemZeroSets.lean#L20-L23)
in an isolated namespace and checks its entire type against the rewritten
theorem. Importing that proof's enclosing module would also bring in
the Skolem assembly and arithmetic validity proofs. The checker verifies
that neither of those modules is imported and that the teaching proof
does not depend on either original declaration.

Run this comparison alone from the repository root with its pinned
Lean toolchain and Mathlib:

```sh
(
  set -e
  lake build +P.Roth.C.CubicDegreeConstant
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/CubicDiscriminantCoefficient.olean" SkolemZero/CubicDiscriminantCoefficient.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckCubicDiscriminantCoefficient.lean
  ' sh "$tmp"
)
