# Why does a generating tuple give a cubic discriminant bound?

A generating tuple for a number field of degree $d$ bounds the log of its
absolute discriminant by $2d^3(1+h)$, where $h$ is the absolute logarithmic
height of the tuple padded with a leading $1$. This is the cubic
discriminant input used in the Skolem zero computation, not the whole
Skolem theorem.

The [proof](Proof.lean) connects four steps.

1. Choose a rational basis from products of at most $d-1$ generators.
   The [spanning argument](ShortGeneratorProducts.lean) is that a stationary
   span is preserved by all generators, and hence is the whole field.
2. Use the [finite-place bounds](FinitePlaceIntegrality.lean) to form a
   [positive common denominator](CommonAlgebraicDenominator.lean). Scale
   the chosen basis by the same power of this denominator to obtain
   [integral entries](IntegralShortGeneratorBasis.lean).
3. Bound each [embedded scaled entry](ScaledGeneratorEmbeddingBound.lean)
   by the relative height to the power $d-1$. Compare the field and
   basis [discriminants](IntegralBasisDiscriminantEstimate.lean) through
   the square of a nonzero integer determinant.
4. [Take logarithms](CubicDiscriminantFromDeterminant.lean) and use
   $\log(d!)\le d(d-1)$ to obtain the cubic coefficient.

Source: [project-03 P.M36681](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean), especially
[the final proof at lines 400–494](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L400-L494).
[StatementData.lean](StatementData.lean) retains the height definitions
from [P.M47247:12–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M47247.lean#L12-L21), the coefficient from
[P.M83133:9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M83133.lean#L9), and the precise generating-tuple
hypothesis and conclusion from
[P.M44426:139–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L139-L144).
The separate [coefficient example](../../SkolemZero/CubicDiscriminantCoefficient.md)
proves computability of the coefficient.

## Replay

```sh
lake env python3 scripts/check_examples.py Notes/CubicDiscriminantBound
