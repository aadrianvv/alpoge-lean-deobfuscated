# Preserve finite additive relations with bounded integers

For $n$ vectors in a $\mathbb Q$-vector space and a coefficient bound
$B$, the original proof assigns integers $\nu_i$ of absolute value
at most $(2B+2)^{4^n}$. A relation $\sum_i y_i v_i=0$ with
$|y_i|\le B$ then holds exactly when $\sum_i y_i\nu_i=0$.

The induction models the tail first, with the larger coefficient
budget $2B^2$. There are two ways to attach the first coordinate.

1. **If a pivot relation exists, eliminate the first coordinate.**
   Let $z$ be a bounded relation with $z_0\ne0$. Given a test $y$,
   the decisive identity is
   $$
   z_0\sum_i y_i v_i=\sum_{i>0}(z_0y_i-y_0z_i)v_i.
   $$
   Each cross coefficient $z_0y_i-y_0z_i$ has absolute value at
   most $2B^2$, so the tail model tests the right-hand side. Scale
   the tail model by $z_0$ and choose the head as the negative
   $z$-weighted tail sum. The integer test is then exactly the
   cross-coefficient test. Nonzero integer scaling is injective
   in a $\mathbb Q$-vector space.
2. **If there is no pivot relation, make the head large.**
   If the tail integers have absolute value at most $H$, its
   $B$-bounded test sums have absolute value at most $nBH$ for a
   tail of size $n$. Choose the head to be $nBH+1$. Any bounded
   test involving it has nonzero integer sum, just as on the
   vector side. A test with zero head coefficient stays in the tail.

Take $B=3$ to test $v_a+v_b=v_d$ and $v_a=v_b$, including repeated
indices. Padding up to $n$ places gives the original bound
$K(n)=8^{4^n}$. The resulting model concerns a finite configuration;
it is not a map preserving every relation in the ambient vector space.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-zilber-pink P.M25899](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M25899.lean)
is in part 13. The [reading edition](../../Edition/P/SpecialPoints/S/SmallIntegerModelsOfAdditiveRelations.lean)
retains the original bound `K` (archive 51, Edition 56).

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `boundedRelationsHaveIntegerModel` | 8–50, `rel` | 13–55 |
| `boundedAdditiveAndEqualityModel` | 52–61, `w881442` | 57–66 |

The rewrite names the budget inequality, the vector and integer
cross-coefficient tests, and the large-head alternative. The archived
corollaries later in P.M25899 feed the
[small integer models used for gradings](../../Edition/P/PureShimura/S/SmallIntegerModelsAndGradings.lean#L20-L21)
(P.M09600:15), the
[separating models for integer pairings](../../Edition/P/SpecialPoints/B/BoundedIntegerPairingsOnFiniteSets.lean#L21-L22)
(P.M77413:16), and the
[finite additive-weight encoding](../../Edition/P/PureShimura/B/BoundedAdditiveWeightsAndGradings.lean#L18-L20)
(P.M67714:15). Those downstream applications are outside this example.

The checker compares both exact types, checks the standard axiom
allowlist and the named proof inputs, and permits only the original
bound definition as a dependency from the original module.

```sh
lake env python3 scripts/check_examples.py Notes/BoundedIntegerAdditiveModels
```
