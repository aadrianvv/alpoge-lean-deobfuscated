# Why can two plane equations leave only finitely many integer points?

Let `G,H ∈ ℚ[X,Y]`, with `G` irreducible and not dividing `H`.
[Proof.lean](Proof.lean) explains how to turn the two equations into
one nonzero equation on each coordinate.

## Eliminate one axis at a time

View the polynomials as polynomials in `Y` with coefficients in
`ℚ[X]`. If `G` already has degree zero in `Y`, use `G` itself.
Otherwise its coefficients are primitive: a nonunit common factor
would contradict irreducibility. Gauss's lemma lets us work over
`ℚ(X)` without creating a new factor or divisibility by `G`.
The two polynomials are now coprime over a field. Write a Bézout
identity `UG + VH = 1` there and clear both denominators. The result
is `aG + bH = r(X)` with `r ≠ 0`.

Mathlib's equivalence between iterated and two-variable polynomials
transports this identity back. Swapping the variables gives a second
identity with right-hand side `s(Y)`. For example, with
`G = Y − X²` and `H = Y − 1`, the identities `H − G = X² − 1`
and `H = Y − 1` give the coordinate choices `{−1, 1}` and `{1}`.

## Read the two conclusions from those identities

- At a common integer zero, both right-hand sides vanish. A nonzero
  one-variable polynomial has finitely many roots, so the possible
  pairs lie in a product of two finite sets.
- Along a polynomial parametrization `(p,q)` on which both equations
  vanish identically, the identities give `r ∘ p = 0` and
  `s ∘ q = 0`. Because `r` and `s` are nonzero, both coordinates
  must be constant. Thus a common **nonconstant** parametrization
  forces `G` to divide `H`.

The [cofinite parametrization chapter](../CofiniteIntegralParametrization/README.md)
uses the original forms of these two facts. They transport identities
from the parametrized image to the curve and make the excluded
intersection with the inverse denominator finite. This example does
not change that chapter or supply a bound on the number of common roots.

## Exact sources and replay

| Project 07 archive | Edition | Reading proof |
| --- | --- | --- |
| [P.M18553:42–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L42-L68), `w797804` | [48–74](../../Edition/P/Arithmetic/B/BinaryEliminationAndFiniteIntersections.lean#L48-L74) | `existsCoefficientBezout` |
| [70–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L70-L80), `w865322` | [76–86](../../Edition/P/Arithmetic/B/BinaryEliminationAndFiniteIntersections.lean#L76-L86) | `existsFirstAxisBezout` |
| [82–96](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L82-L96), `w402466` | [88–102](../../Edition/P/Arithmetic/B/BinaryEliminationAndFiniteIntersections.lean#L88-L102) | `existsSecondAxisBezout` |
| [98–115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L98-L115), `w984606` | [104–121](../../Edition/P/Arithmetic/B/BinaryEliminationAndFiniteIntersections.lean#L104-L121) | `dividesOfCommonParametrization` |
| [117–136](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L117-L136), `w997866` | [123–142](../../Edition/P/Arithmetic/B/BinaryEliminationAndFiniteIntersections.lean#L123-L142) | `finiteCommonIntegerZeros` |

These proofs adapt the Alpöge–Anonymous–Claude source. The translation
uses Mathlib's iterated-polynomial equivalence in place of the archive's
local construction. [Check.lean](Check.lean) imports the actual Edition,
compares all five types, and checks their declaration origins, dependencies
and axioms. The teaching proof itself imports only Mathlib.

~~~sh
python3 scripts/check_examples.py Notes/BinaryCurveElimination --plan
lake env python3 scripts/check_examples.py Notes/BinaryCurveElimination
~~~
