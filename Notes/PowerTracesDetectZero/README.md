# Why do the first d power traces detect the zero element?

Let $K/k$ be a finite field extension of degree $d$ in characteristic
zero, and let $\chi_u$ be the characteristic polynomial of multiplication
by $u\in K$. Evaluating at $t\in k$ gives

$$
\chi_u(t)=N_{K/k}(t-u).
$$

Over an algebraically closed extension of $k$, the norm on the right is
$\prod_\sigma(t-\sigma(u))$, with one factor for each $k$-embedding.
The equality for all $t\in k$ identifies the polynomial because $k$ is
infinite. In the same extension, each $\operatorname{Tr}_{K/k}(u^r)$
becomes the power sum $\sum_\sigma\sigma(u)^r$. This transports the
existing Newton identity for a product of linear factors to $\chi_u$.

For the vanishing result, use only its **last** instance:

$$
\sum_{i=0}^{d-1} [X^{d-i}]\chi_u\,
  \operatorname{Tr}_{K/k}(u^{d-i}) = -d\,\chi_u(0).
$$

Every trace on the left vanishes by assumption, and $d\ne0$ in $k$.
Thus $\chi_u(0)=N_{K/k}(-u)=0$. A field norm vanishes only at zero, so
$u=0$. The source first kills every non-leading coefficient and then
uses Cayley–Hamilton. The constant coefficient already suffices.

For example, $\sqrt 2\in\mathbb Q(\sqrt 2)$ has trace zero, but its square
has trace $4$: vanishing of the first trace alone does not force zero.

## Source and replay

These are three Alpöge–Anonymous–Claude results from project-02
[P.M67563:15–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M67563.lean#L15-L70),
with a byte-identical [project-03 copy](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M67563.lean#L15-L70).
The [Reading Edition](../../Edition/P/Arithmetic/N/NewtonIdentitiesForMultiplicationCharpoly.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Split the multiplication characteristic polynomial | `w509224`, 15–27 | 21–33 |
| Transport the Newton identity to power traces | `w859005`, 33–43 | 39–49 |
| Deduce vanishing of the field element | `w824102`, 45–70 | 51–76 |

The linear-factor Newton identity from
[P.M07400:22–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M07400.lean#L22-L43)
is retained, not reproved here. The original
[P.M82448:127,148](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M82448.lean#L127-L148)
uses the trace identity and the vanishing result. This chapter does not
cover the later coefficient integrality and scaling lemmas.

The check imports the actual Reading Edition declarations and compares
all three full types by kernel equality. It also checks binder modes,
universes, declaration origins, standard axioms and the independent
proof use of the Newton-to-norm argument.

    lake env python3 scripts/check_examples.py Notes/PowerTracesDetectZero
