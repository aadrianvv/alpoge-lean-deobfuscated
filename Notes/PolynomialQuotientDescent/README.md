# When does a polynomial quotient lose its denominator?

Suppose `u(t)` is a polynomial and can be written as
`r(c(t))/s(c(t))`, where `c` is nonconstant and the denominator is
nonzero. [Descend.lean](Descend.lean) proves that `u(t) = q(c(t))`
for a polynomial `q`. The theorem keeps the original cross-multiplied
hypothesis `u * s.comp c = r.comp c`.

First divide `r` and `s` by their gcd. Composition with a nonconstant
polynomial does not kill a nonzero polynomial, so the common factor
can still be canceled after substitution. Write the reduced fraction
as `R/S`, and choose Bézout coefficients `A R + B S = 1`.
Since `R(c) = u S(c)`, substitution gives the explicit inverse:
`(A(c) u + B(c)) S(c) = 1`.

Thus `S(c)` is a unit. Its degree is zero, and composition multiplies
degrees, so `S` itself is a nonzero scalar. Dividing `R` by that
scalar gives the desired `q`. Only the **reduced** denominator has
to be constant.

[Check.lean](Check.lean) compares the exact theorem type, checks the
proof dependencies and axioms, and verifies a concrete consequence
over `ℚ`: `t` is not a rational expression in `t²` with nonzero
denominator, since that would make its degree even.

## Source and replay

[Project 07, P.M32942:152–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L152-L184)
([Edition:157–189](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c69061e83bf4354682809f0cda9db915620e9973/Edition/P/Arithmetic/P/PolynomialGeneratorAndReparametrization.lean#L157-L189)) is the exact source passage.
The later proof [uses it on both coordinates](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L190-L219)
after finding their polynomial field generator. This example does not
prove that generator theorem or the later reparametrization.

From the repository root with its pinned toolchain and Mathlib:

~~~sh
python3 scripts/check_examples.py Notes/PolynomialQuotientDescent --plan
lake env python3 scripts/check_examples.py Notes/PolynomialQuotientDescent --record
python3 scripts/check.py
~~~
