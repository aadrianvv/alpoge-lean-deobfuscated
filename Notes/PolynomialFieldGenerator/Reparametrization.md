# How do the new coordinates recover the parameter?

The [generator argument](README.md) chooses a nonconstant polynomial
`c` with `K(p(t), q(t)) = K(c(t))`. The
[quotient argument](../PolynomialQuotientDescent/README.md) then gives
polynomials `p₁` and `q₁` with `p = p₁ ∘ c` and `q = q₁ ∘ c`.
[Reparametrize.lean](Reparametrize.lean) proves the last assertion:
there are polynomials `A(U,V)` and `B(U,V)` with

`A(p₁(X), q₁(X)) = X · B(p₁(X), q₁(X))` and
`B(p₁(X), q₁(X)) ≠ 0`.

For example, if the original coordinates are `t⁴,t⁶), take
`c(t) = t²` and the new coordinates `X²,X³`. Their quotient
`X³/X²` recovers the new parameter wherever the denominator is nonzero.

The proof finds a quotient `A(p,q)/B(p,q)` for the nonconstant
generator `c`. This denominator cannot vanish identically, since
Lean's total field division would then give `c = 0`. After
substitution by `c`, the desired identity in the new coordinates is
exactly that original quotient identity, with denominators cleared.
Substitution by a nonconstant polynomial is injective, so the new
identity holds before substitution. Nonvanishing of the new denominator
also follows from its nonzero image under substitution.

[CheckReparametrization.lean](CheckReparametrization.lean) compares
the exact type from
[project 07 P.M32942:186–228](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L186-L228)
([Edition:191–233](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/299d4d5f8e64d1bbcc0105a883349daff3208a11/Edition/P/Arithmetic/P/PolynomialGeneratorAndReparametrization.lean#L191-L233)).
It checks the proof dependencies and axioms, including the use of the
two preceding teaching proofs. The conclusion is a rational inverse
identity with a nonzero polynomial denominator, not an inverse defined
at every point or a global injectivity claim.

From the repository root with its pinned tools and the previous two
teaching dependencies in the checkout:

~~~sh
python3 scripts/check_examples.py Notes/PolynomialFieldGenerator --plan
lake env python3 scripts/check_examples.py Notes/PolynomialFieldGenerator --record
python3 scripts/check.py
~~~

This runs the generator comparison and the new end comparison in the
same example. The quotient and difference-divisibility proof files
are dependencies; their independent checkers belong to their own
examples.
