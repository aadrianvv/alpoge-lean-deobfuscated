# When does a coefficient force the divisor's degree?

Write a polynomial in two variables as a polynomial in `Y` whose
coefficients are polynomials in `X`. Suppose `c(X)` is a nonconstant
coefficient of `Φ` and `Φ` divides `c(Y) - c(X)`. [Degree.lean](Degree.lean)
checks that the degree of `c` is at most the degree of `Φ` in `Y`.

Say `c` has degree `d` and is the coefficient of `Y^i`. After
switching `X` and `Y`, the coefficient of `Y^d` has a nonzero
`X^i` term. So the switched divisor already uses at least `d`
degrees in `Y`. The switched difference is just the negative of
the original, so its degree in `Y` is exactly `d`.

The quotient therefore has degree zero in `Y`. Its one coefficient
could still be a polynomial in `X`. Now compare leading coefficients:
their product is a nonzero scalar, so degree additivity in `X` forces
that coefficient to be a scalar too. Switching back leaves the scalar
unchanged. This gives degree equality in the proof; the exported
statement keeps the source's inequality.

[Check.lean](Check.lean) compares all three original theorem types and
checks the proof steps, independence from the source proofs, and
axioms. It also checks a concrete obstruction over `ℚ`:
`Y - X²` cannot divide `X² - Y²`, because its coefficient
`c(X) = -X²` would force `2 ≤ 1`.

## Source and replay

[Project 07, P.M64172:16–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M64172.lean#L16-L87)
([Edition:21–92](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/87497b092c4915b3b3ed00c70507b3df99d1f660/Edition/P/Arithmetic/C/CoefficientDegreeFromDifferenceDivisibility.lean#L21-L92)) proves the coefficient swap, the
degree of the difference, and the divisor bound. The bound is used
[in P.M32942:135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L129-L150) to compare the
degrees of two intermediate field extensions. This example does not
prove the generator or reparametrization theorem.

With the pinned tools, from the repository root:

~~~sh
python3 scripts/check_examples.py Notes/PolynomialDifferenceDivisibility --plan
lake env python3 scripts/check_examples.py Notes/PolynomialDifferenceDivisibility --record
python3 scripts/check.py
~~~
