# Why a torus minimum cannot turn negative after the cutoff

In the stable-class proof, let `value x` be the minimum over the torus.
It is continuous. The elimination argument says either `value x = 0` or
`equation x (value x) = 0`. After the cutoff, `equation x 0 ≠ 0`.

* If the minimum is zero at some point after the cutoff, continuity keeps its
  graph off the equation's zero set nearby. Only the zero alternative remains.
* A positive minimum also stays nonnegative nearby, by continuity. Thus the
  nonnegative set is open in the ray and closed by continuity. The ray is
  connected, and eventual nonnegativity puts a point in the set.

For comparison, take `value x = x - 1` and `equation x y = y - (x - 1)`
on `x > 0`. The value is always a root and eventually nonnegative, but it
is negative on `0 < x < 1`. Here `equation 1 0 = 0`, exactly where the
nonvanishing condition fails.

## Archive map


| Project 03 source | Teaching declaration |
| --- | --- |
| [P.M82547:7–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M82547.lean#L7-L16), `w916878` | `rootBranchIsLocallyZero` |
| [P.M82547:18–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M82547.lean#L18-L71), `w673473` | `propagateNonnegativityAlongOpenRay` |

The second theorem is used in [P.M15772:272–275](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L272-L275)
to bound the torus minimum; that torus step is applied at
[P.M74638:96–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74638.lean#L96-L101). This file does not
reprove compactness of the torus, the elimination argument, or the effective
size of the cutoff. The connected-ray proof replaces the original
first-nonnegative-point argument; the theorem types are unchanged.

## Narrow replay from the repository root

Use the repository's pinned Lean and Mathlib with the Mathlib objects cached.
The comparator imports one Edition module, not the torus argument or the full
published positivity theorem.

```sh
lake build +P.Roth.C.ContinuousRootNonnegativityPropagation
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemPositivity"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemPositivity/PropagateStableNonnegativity.olean" \
      SkolemPositivity/PropagateStableNonnegativity.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemPositivity/CheckPropagateStableNonnegativity.lean
  ' sh "$tmp"
)
