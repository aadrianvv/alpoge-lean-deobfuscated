# Remove a logarithmic error from its own bound

Suppose $u,b\ge 0$ and $u\le a+b\log(1+u)$. The logarithm on the right
still depends on the unknown $u$. This proof replaces it with a bound
that has no $u$ on the right:

1. Set $g(t)=t-\log(1+t^2)$. Its derivative is
   $1-2t/(1+t^2)=(t-1)^2/(1+t^2)\ge 0$. Thus $g(t)\ge g(0)=0$
   for $t\ge0$. At $t=\sqrt u$, this says $\log(1+u)\le\sqrt u$.
2. Since $b\ge0$, substitute this in the original inequality.
   The square $(b-\sqrt u)^2\ge0$ gives
   $b\sqrt u\le(b^2+u)/2$. Moving the remaining $u/2$ to the left
   gives $u\le2a+b^2$. No assumption on the sign of $a$ is needed.

This is the logarithmic premise supplied in
[P.M48687:124–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128) and used in
[P.M18667:82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L82), where $u$ is the absolute size
of the exponent. The [readable exponent proof](ExponentialZeroHeightBound.md)
uses this same premise. The other five height premises are unchanged.

## Archive map


| Project 03 source | Reading |
| --- | --- |
| [P.M31919:9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M31919.lean#L9-L15), `w165188` | `logAddOneLeSqrt` and its derivative helpers replace the archived exponential Taylor argument. |
| [P.M31919:17–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M31919.lean#L17-L23), `w480583` | `absorbLogarithmicSelfBound`, the exact expanded predicate from [P.M35475:31–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M35475.lean#L31-L32). |

## Narrow replay from the repository root

Use the repository's pinned Lean and Mathlib with cached Mathlib objects.
The teaching proof itself imports only Mathlib.

```sh
lake build +P.Roth.L.LogarithmicSelfBoundInversion
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/AbsorbLogarithmicSelfBound.olean" \
      SkolemZero/AbsorbLogarithmicSelfBound.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckAbsorbLogarithmicSelfBound.lean
  ' sh "$tmp"
)
```

The check compares the entire original type and axiom set. It rejects use
of the original Edition proof and checks that the new proof really uses
derivative monotonicity.
