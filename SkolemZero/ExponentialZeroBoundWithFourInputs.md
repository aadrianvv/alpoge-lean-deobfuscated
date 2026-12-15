# The exponential-zero bound with four explicit height inputs

The [six-input exponent theorem](ExponentialZeroHeightBound.md) takes two
estimates that can now be supplied by separate readable proofs:

- [Integer polynomial evaluation](IntegerPolynomialEvaluationHeight.md)
  bounds the height of each evaluated coefficient. It treats evaluation
  as a weighted sum and computes the exact sup norm of the powers before
  relaxing to the original bound.
- [Logarithmic absorption](AbsorbLogarithmicSelfBound.md) removes the
  unknown exponent from the logarithm on the right of its own bound. It
  uses the nonnegative derivative of `t - log (1 + t^2)` and the square
  `(b - sqrt u)^2`.

[ExponentialZeroBoundWithFourInputs.lean](ExponentialZeroBoundWithFourInputs.lean)
feeds those proofs to the existing readable exponent argument. The
vanishing-sum ratios, lower height for nontorsion, coordinate height, and
basic height lower bounds are still hypotheses. There is no new cutoff,
no new arithmetic constant, and no assertion about the generator
discriminant or either published Skolem clause here.

## Exact source

- [P.M18667:10–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L10-L90), `w781877`, is the six-input
  theorem. It uses the two premises at [line 36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L33-L44)
  and [line 82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L77-L90).
- The old proofs of those premises are [P.M97467:12–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M97467.lean#L12-L41)
  and [P.M31919:17–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M31919.lean#L17-L23), supplied together by
  [P.M48687:124–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128). The new checker compares
  with the [Edition theorem](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/840cca74b090a90d4a5f1d10b609d6bba799a5fe/Edition/P/Roth/R/RecurrenceBoundFromPowerSumEstimates.lean#L15-L17)
  after precisely those two arguments have been supplied. It neither
  claims the exact original *six-input* type for the four-input theorem nor
  allows the new proof to call the old three proofs.

## Narrow replay from the repository root

Use the repository pins with cached Mathlib objects. The command below
checks just these additions and the existing exponent comparison, not the
whole SkolemZero directory.

```sh
lake build +P.Roth.R.RecurrenceBoundFromPowerSumEstimates \
  +P.Roth.I.IntegerEvaluationHeightBound +P.Roth.L.LogarithmicSelfBoundInversion
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    for source in ExponentialZeroHeightBound IntegerPolynomialEvaluationHeight \
      AbsorbLogarithmicSelfBound ExponentialZeroBoundWithFourInputs; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        -o "$dir/SkolemZero/$source.olean" "SkolemZero/$source.lean"
    done
    for check in CheckExponentialZeroHeightBound CheckIntegerPolynomialEvaluationHeight \
      CheckAbsorbLogarithmicSelfBound CheckExponentialZeroBoundWithFourInputs; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        "SkolemZero/$check.lean"
    done
  ' sh "$tmp"
)
```

This narrow command does not create an official example replay record.
After these sources land in an approved checkout, the maintainer's
`lake env python3 scripts/check_examples.py SkolemZero --record` checks
the entire directory at its current pinned inputs.
