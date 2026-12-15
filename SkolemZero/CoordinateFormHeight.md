# Keeping one coordinate cannot increase form height

For a vector $a=(a_i)$ over a number field, form height uses the projective
vector $(1,a_0,\ldots,a_{n-1})$. At any place $v$, the local factor for
the one-coordinate form $a_j$ is $\max(1,|a_j|_v)$, at most
$\max(1,\max_i |a_i|_v)$ for the full form.

The Lean proof makes the coordinate selection explicit. If `select`
chooses coordinates of the original vector, the augmented selection sends
slot zero to zero and each remaining slot to the successor of its chosen
coordinate. Every value used by the smaller supremum is therefore already
included in the larger one. Taking `select` to be constant on the sole
position of a singleton gives the one-coordinate comparison. This
argument applies unchanged to the finite and infinite places.

The existing [place-to-global comparison](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d9ba46110fe6a86a4ec088ab71dca4a75adfac88/Edition/P/Roth/A/ApproximationFormProductIdentity.lean#L36-L54)
multiplies the local inequalities and applies the normalized logarithm.
It is retained, not reproved here.

## Source and use


| Project 03 source | Reading |
| --- | --- |
| [P.M98213:13–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M98213.lean#L13-L21), `w446737` | `supOfSingleCoordinateLe`, derived from the augmented selection map. |
| [P.M98213:23–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M98213.lean#L23-L26), `w450239` | `coordinateFormHeightLe : CoordinateFormHeightBound`, the exact predicate from [P.M35475:28–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M35475.lean#L28-L29). |

[P.M48687:128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128) supplies this proof to
[P.M18667:37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L33-L38).
There the bound lets a common base-vector height replace the height of
each individual exponential base. The [readable exponent proof](ExponentialZeroHeightBound.md)
takes this same premise. Its other estimates are unchanged.

## Narrow replay from the repository root

Use the repository's pinned Lean and Mathlib with cached Mathlib objects.
The comparator builds eleven Edition modules, including the comparison
root; it does not build the exponent bound or the full zero routes.

```sh
lake build +P.Roth.S.SingleCoordinateHeightBound
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/CoordinateFormHeight.olean" \
      SkolemZero/CoordinateFormHeight.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckCoordinateFormHeight.lean
  ' sh "$tmp"
)
```

The check compares both original declaration types and their axiom
sets, including the private supremum step. It checks that the readable
proof uses the selection map and the existing place-to-global comparison,
not either original P.M98213 proof.
