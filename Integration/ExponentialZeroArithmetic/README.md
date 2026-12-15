# Five estimates behind the exponential-zero bound

At a zero of a nondegenerate polynomial-exponential sum, substitute
`c_i = P_i(k)` and keep the original bases. The vanishing-sum ratio
estimate gives two indices whose base ratio controls a term of the
form $|k|\,h(\beta_i/\beta_j)$. **That estimate is the one hypothesis
left by this chapter.** The five other estimates have separate jobs in
the same argument:

1. [Integer evaluation](../../SkolemZero/IntegerPolynomialEvaluationHeight.md)
   bounds $h(P_i(k))$ in terms of the coefficient height and a term
   proportional to $\log(1+|k|)$. The evaluation weights are the
   actual powers of the integer $k$.
2. [Coordinate form height](../../SkolemZero/CoordinateFormHeight.md)
   bounds the height of each base by the height of the whole base
   vector. Prepending 1 makes this a restriction of the same
   coordinate maximum at every place.
3. [Basic height bounds](../../Notes/ExponentialZeroArithmetic/BasicHeightBounds.lean)
   keep the form-height budget nonnegative and show that the
   discriminant correction does not shrink it. The exact input also
   bounds the supremum of a nonzero integer vector, even though the
   exponent proof only uses its form-height part.
4. [The nontorsion height gap](../../Notes/NontorsionHeightGap/README.md)
   gives $1\le (2dT)h(\beta_i/\beta_j)$, where
   $T=d(2\cdot 6^d+1)^{d+1}+1$. This lets the ratio height turn the
   vanishing-sum estimate into a bound for $|k|$ itself.
5. [Logarithmic absorption](../../SkolemZero/AbsorbLogarithmicSelfBound.md)
   turns $u\le a+b\log(1+u)$ into $u\le 2a+b^2$, keeping the same
   exponent-bound constant as the archive.

The [three-input proof](../../SkolemZero/ExponentialZeroBoundWithThreeInputs.md)
already combines Steps 1, 2 and 5. This chapter supplies Steps 3 and 4
to that same proof, rather than copying the exponent argument or changing
its constant. No computable proximity witness, vanishing-sum ratio
proof, or published Skolem statement is supplied here.

## Exact source

| Argument | Archive source |
| --- | --- |
| Exponent deduction | [P.M18667:10–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L10-L90), `w781877` |
| Height gap | [P.M09757:129–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M09757.lean#L129-L202), `w011300` |
| Integer evaluation | [P.M97467:12–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97467.lean#L12-L41), `w750351` |
| Coordinate height | [P.M98213:13–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M98213.lean#L13-L26), `w446737` and `w450239` |
| Logarithmic absorption | [P.M31919:9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M31919.lean#L9-L23), `w165188` and `w480583` |
| Basic lower bounds | [P.M52458:12–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M52458.lean#L12-L46), including `w919407` |

The exact specialization is
`w781877 ratios w011300 w750351 w450239 w480583 w919407`.
These are the last five arguments applied at
[P.M48687:126–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128).
The checker derives the comparison type from this application with
reversible Edition names, compares the full type and exact axioms, and
checks that the new proof calls the readable estimates.

## One narrow manual pinned replay

This chapter spans the `SkolemZero/` and `Notes/` roots. Keep it
out of their ordinary topic receipts; use one manual comparison
instead. With the prerequisite sources available, the comparison
builds 18 Edition modules:

```bash
(
  set -e
  build=$(mktemp -d)
  trap 'rm -rf -- "$build"' EXIT
  lake build +P.Roth.R.RecurrenceBoundFromPowerSumEstimates \
    +P.Roth.E.ExplicitHeightGapForNontorsionElements +P.Roth.I.IntegerEvaluationHeightBound \
    +P.Roth.S.SingleCoordinateHeightBound +P.Roth.L.LogarithmicSelfBoundInversion \
    +P.Roth.B.BasicHeightLowerBounds
  modules=()
  for name in StatementData FinitePlaceIntegrality CommonAlgebraicDenominator \
    ScaledGeneratorEmbeddingBound; do
    modules+=("Notes/CubicDiscriminantBound/$name")
  done
  modules+=("Notes/NontorsionHeightGap/BoundedPolynomialPool" "Notes/NontorsionHeightGap/Proof")
  modules+=("Notes/ExponentialZeroArithmetic/BasicHeightBounds")
  for name in ExponentialZeroHeightBound IntegerPolynomialEvaluationHeight CoordinateFormHeight \
    AbsorbLogarithmicSelfBound ExponentialZeroBoundWithThreeInputs; do
    modules+=("SkolemZero/$name")
  done
  modules+=("Integration/ExponentialZeroArithmetic/Proof")
  lake env bash -ec '
    dir=$1
    shift
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    for source do
      mkdir -p "$dir/$(dirname "$source")"
      lean -R . -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        -o "$dir/$source.olean" "$source.lean"
    done
    lean -R . -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      Integration/ExponentialZeroArithmetic/Check.lean
  ' bash "$build" "${modules[@]}"
)
```

This does not build the subspace proof or either published zero clause.
