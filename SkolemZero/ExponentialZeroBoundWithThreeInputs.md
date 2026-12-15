# The exponential-zero bound with three explicit height inputs

The [six-input exponent proof](ExponentialZeroHeightBound.md) takes
three estimates for which there are now readable proofs:

- [Integer polynomial evaluation](IntegerPolynomialEvaluationHeight.md)
  bounds the height of each evaluated coefficient. It treats evaluation
  as a weighted sum and computes the exact supremum of the powers before
  relaxing to the original bound.
- [Coordinate form height](CoordinateFormHeight.md) bounds the height of
  each base by the height of the full vector of bases. At every place,
  the coordinates of the smaller augmented vector already occur in the
  full one.
- [Logarithmic absorption](AbsorbLogarithmicSelfBound.md) removes the
  unknown exponent from the logarithm on the right of its own bound. It
  uses the nonnegative derivative of `t - log (1 + t^2)` and the square
  `(b - sqrt u)^2`.

[ExponentialZeroBoundWithThreeInputs.lean](ExponentialZeroBoundWithThreeInputs.lean)
feeds those three proofs to the existing readable exponent argument.
The vanishing-sum ratio estimate, the height gap for nontorsion elements,
and the basic form-height and supremum lower bounds are still hypotheses.
The bound constant is unchanged. This step does not prove a generator
discriminant estimate or either published Skolem clause.

## Exact source

[P.M18667:10–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L10-L90),
`w781877`, is the six-input theorem. It uses evaluation and coordinate
height at [lines 36–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L36-L37)
and logarithmic absorption at [line 82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L82).
The three original proofs, `w750351`, `w450239`, and `w480583`, are
supplied in that order at [P.M48687:128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128).

The checker specializes the [Edition theorem](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/d9ba46110fe6a86a4ec088ab71dca4a75adfac88/Edition/P/Roth/R/RecurrenceBoundFromPowerSumEstimates.lean#L15-L17)
with its three original proofs, leaving the other arguments abstract.
It compares the entire resulting type by definitional equality and
compares the axiom sets. It also checks that the teaching statement
calls all three premise proofs and the readable six-input argument
without delegating to their Edition counterparts.

## Narrow replay from the repository root

Use the repository pins with cached Mathlib objects. The command builds
15 Edition modules and checks just these additions and the existing
exponent comparison, not the whole SkolemZero directory.

```sh
lake build +P.Roth.R.RecurrenceBoundFromPowerSumEstimates \
  +P.Roth.I.IntegerEvaluationHeightBound +P.Roth.S.SingleCoordinateHeightBound \
  +P.Roth.L.LogarithmicSelfBoundInversion
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemZero"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    for source in ExponentialZeroHeightBound IntegerPolynomialEvaluationHeight \
      CoordinateFormHeight AbsorbLogarithmicSelfBound ExponentialZeroBoundWithThreeInputs; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        -o "$dir/SkolemZero/$source.olean" "SkolemZero/$source.lean"
    done
    for check in CheckExponentialZeroHeightBound CheckIntegerPolynomialEvaluationHeight \
      CheckCoordinateFormHeight CheckAbsorbLogarithmicSelfBound CheckExponentialZeroBoundWithThreeInputs; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        "SkolemZero/$check.lean"
    done
  ' sh "$tmp"
)
```

This narrow command does not create an official example replay record.
A record for this candidate requires replaying the complete SkolemZero
directory at its current pinned inputs.
