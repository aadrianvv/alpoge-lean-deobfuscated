# Height of an integer evaluation: count the powers exactly

Write $P(k)$ as the integer linear combination of the coefficient vector
padded to length $e+1$, with weights $(1,k,\ldots,k^e)$. The first
weight is $1$, so the vector is not zero even if $k=0$. The archived
[integer linear-combination bound](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/9a5cb33b7e8d804e950a75da17bc9e7239bcc093/Edition/P/Roth/I/IntegerLinearCombinationHeight.lean#L155-L170)
adds $\log((e+1)\lVert(1,k,\ldots,k^e)\rVert_\infty)$ to the height
of that padded coefficient form.

The exact weight norm is $\max(1,|k|)^e$: every power is at most that,
and the first coordinate attains it if $|k|\le1$, the last if $1\le|k|$.
Consequently the logarithmic cost is
$\log(e+1)+e\log\max(1,|k|)$. We relax the radius to $|k|+1$ only at the
end, to match the archived theorem exactly.

## Source and use


- [P.M97467:12–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97467.lean#L12-L41), `w750351`, is
  `integerPolynomialEvaluationHeight : IntegerEvalHeightBound`.
  [P.M35475:23–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M35475.lean#L23-L26) defines that premise.
- [P.M48687:124–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128) supplies this proof
  to the exponent bound, where [P.M18667:36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L33-L44)
  applies it separately to the polynomial at each summand. The readable
  exponent proof appears in [ExponentialZeroHeightBound.md](ExponentialZeroHeightBound.md).

This redoes the evaluation step, not the proof of the linear-combination
height estimate or the other five premises of the exponent bound.

## Narrow replay from the repository root

Use the repository's pinned Lean and Mathlib with cached Mathlib objects.
The single comparison root covers nine project-03 Edition modules.

```sh
lake build +P.Roth.I.IntegerEvaluationHeightBound
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemZero/IntegerPolynomialEvaluationHeight.olean" \
      SkolemZero/IntegerPolynomialEvaluationHeight.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemZero/CheckIntegerPolynomialEvaluationHeight.lean
  ' sh "$tmp"
)
```

The check compares the entire original type and axiom set. It rejects
delegation to the original evaluation theorem and requires use of the
exact weight norm and the existing integer linear-combination estimate.
