# How does a rational parametrization reach integer points at integer parameters?

Let `G = 0` be an irreducible plane curve over the rationals. Suppose
`p, q` are rational-coefficient polynomials, not both constant, with
`G(p, q) = 0`. [Parametrize.lean](Parametrize.lean) gives new
rational-coefficient polynomials that reach every integer point on
the curve outside a finite set at some integer parameter.

## Recover the parameter at a curve point

The [polynomial reparametrization](../PolynomialFieldGenerator/Reparametrization.md)
gives coordinates `p₁, q₁` and an inverse `A/B` along those coordinates.
Because `B(p₁,q₁) ≠ 0` as a polynomial, `G` cannot divide `B`.
The original finite-intersection lemma excludes only finitely many
integer points with `G = B = 0`.

An identity along a parametrization need not yet hold at every point
of the curve. For each coordinate, clear the necessary power of `B`
by homogenizing the coordinate polynomial. The original divisibility
lemma shows that each resulting difference is a multiple of `G`.
At a curve point off `B = 0`, these differences vanish, so cancellation
recovers both coordinates at the rational parameter `τ = A/B`.

## Make all those parameters integral with one scale

Pick one of `p₁, q₁` with positive degree and call it `w`. Its value at
each recovered `τ` is an integer. In [Denominator.lean](Denominator.lean),
clear the coefficient denominators of `w` once to get `P = b w` over the
integers. If `w(τ) = m` with `m` integral, then `τ` is a root of
`P - b m`. Only the constant coefficient changes. The rational-root
theorem makes the denominator of `τ` divide the fixed, nonzero leading
coefficient `a` of `P`. Thus `t = a τ` is an integer, with the same
scale `a` for every point. Substitute `a⁻¹ X` in both coordinates so
that the new polynomials give the point at the integer input `t`.

For example, for `w(T) = 2T² + 1/2` take `P(T) = 4T² + 1`.
Whenever `w(τ)` is an integer, `4τ` is an integer. In particular
`τ = 1/2` gives the value `1`. The argument does not assert an optimal scale.

## Sources and replay

- [Project 07, P.M18849:17–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18849.lean#L17-L77)
  ([Edition:23–83](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/e1c050e102baef9316a06ffa5d505a7946fb945b/Edition/P/Arithmetic/I/IntegralParametrizationOutsideFiniteSet.lean#L23-L83)):
  `integral_parametrization_cofinite`.
- [Project 07, P.M77986:47–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M77986.lean#L47-L84)
  ([Edition:53–90](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/e1c050e102baef9316a06ffa5d505a7946fb945b/Edition/P/Arithmetic/P/PolynomialParametrizationIdentities.lean#L53-L90)):
  `exists_denominator_for_integral_values`.

This chapter uses the readable polynomial inverse and the readable
fixed-denominator proof, while reusing the original
[divisibility and finite-intersection results](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M18553.lean#L98-L136)
and
[composition and homogenization identities](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M77986.lean#L18-L45).
It does not prove that every integer input gives an integer point, give a
bound on the size of the exceptional set, or prove a packing or pairing result.

[Check.lean](Check.lean) compares both complete theorem types with the
unchanged Edition. It checks which proof steps are used and which axioms
they need, and forbids using the original inverse, denominator bound,
or cofinite proof instead of the readable ones. It also checks why the
positive-degree hypothesis cannot simply be dropped for the denominator
bound: the constant zero polynomial takes integer values on every
rational input.

From the repository root with the pinned tools and preceding polynomial
chapter in place:

~~~sh
python3 scripts/check_examples.py Notes/CofiniteIntegralParametrization --plan
lake env python3 scripts/check_examples.py Notes/CofiniteIntegralParametrization --record
python3 scripts/check.py
~~~
