# When do two polynomials generate the field of one polynomial?

Let `t` be the rational-function parameter and let `E = K(p(t), q(t))`,
where `p` and `q` are not both constant. [Generator.lean](Generator.lean)
shows that a single nonconstant polynomial `c(t)` generates exactly
`E`. For example, `K(t⁴, t⁶) = K(t²)): the quotient `t⁶/t⁴` gives
`t²`, and the two original generators are powers of it. The proof
below works when there is no equally transparent quotient.

1. Pick a nonconstant polynomial `u(t)` in `E`. The polynomial
   `u(Y) - u(t)` vanishes at `Y = t`. After making it monic, its
   coefficients lie in `K[t]` when viewed in `K(t)[Y]`. The monic
   minimal polynomial of `t` over `E` divides it. The integrally
   closed version of Gauss's lemma gives a lift `Φ` over `K[t]`;
   monicity removes the scalar from that lemma.
2. Some coefficient `c(t)` of `Φ` is nonconstant, since otherwise
   `Φ` would be a nonzero polynomial relation for `t` over `K`.
   Its image lies in `E`, and the same vanishing argument now shows
   that `Φ` divides `c(Y) - c(t)`. The
   [difference-divisibility lemma](../PolynomialDifferenceDivisibility/README.md)
   gives `deg c ≤ deg_Y Φ`. These are respectively
   `[K(t):K(c(t))]` and `[K(t):E]`. Together with
   `K(c(t)) ⊆ E`, this degree comparison forces equality.

The claims are the exact polynomial-coefficient lift and the
two-polynomial generator statement from
[project 07, P.M32942:45–81 and 83–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L45-L150)
([Edition:50–155](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/ff938e5d7c31685377cbed6d33809e60b1ee4f4d/Edition/P/Arithmetic/P/PolynomialGeneratorAndReparametrization.lean#L50-L155)). The source invokes
[P.M64172](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M64172.lean#L32-L87)
[at line 135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-07/src/P/M32942.lean#L129-L150).
The later quotient-composition and curve reparametrization results
are not part of this example.

[Check.lean](Check.lean) compares the pair-field abbreviation and both
theorem types against the original Edition declarations. It checks the
proof dependencies and axioms, including that the rank comparison
uses the teaching difference-divisibility proof. The teaching files
need no Edition code or general Lüroth theorem.

With `Notes/PolynomialDifferenceDivisibility/Degree.lean` in the
checkout, run from the root with the pinned tools:

~~~sh
python3 scripts/check_examples.py Notes/PolynomialFieldGenerator --plan
lake env python3 scripts/check_examples.py Notes/PolynomialFieldGenerator --record
python3 scripts/check.py
~~~
