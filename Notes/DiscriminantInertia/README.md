# Why a discriminant divisor gives inertia that moves an embedding

Let $\ell$ be a rational prime dividing the discriminant of a number
field $F$. The archived result finds a prime $P$ of $\mathcal O_F$
above $\ell$ with ramification index $e_P>1$ over $\mathbb Q$.

Now suppose $L/\mathbb Q$ is a Galois number field admitting an embedding
of $F$, and fix a prime $w$ of $\mathcal O_L$ above $\ell$
(the original premise is $|\ell|_w<1$). The second theorem produces an
embedding $a:F\to L$ and an inertia element $\sigma$ at $w$ for which
$\sigma\circ a\ne a$. It does not assert that every inertia element
moves every embedding.

1. **Find a ramified prime.** If every prime containing $\ell$ were
   unramified, the discriminant criterion would say that $\ell$ does
   not divide the discriminant. The intermediate index for
   $\mathbb Z\to\mathcal O_{\mathbb Q}$ is one, so passing through
   $\mathcal O_{\mathbb Q}$ does not change $e_P$.
2. **Embed a uniformizer.** The original prime-realizing embedding
   theorem chooses $a$ so that $w$ induces $P$. For a uniformizer
   $\pi$ at $P$, its order at $P$ is one. The retained order-transport
   identity becomes

   $$
   e_w=e_P\,\operatorname{ord}_w(a(\pi)),
   $$

   with $e_w$ also measured over $\mathbb Q$. If the order on the
   right were $e_w m$ for an integer $m$, canceling the positive $e_w$
   would give $1=e_Pm$. This contradicts $e_P>1$.
3. **Use the inertia criterion.** The retained nondivisibility criterion
   says that some inertia element at $w$ moves $a(\pi)$. Consequently
   that element changes the map $a$.

For a numerical illustration, if $e_P=2$ and $e_w=6$, the displayed
identity forces the embedded order to be $3$, not a multiple of $6$.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.

| Teaching declaration | Archive, project 04 | Reading edition |
| --- | --- | --- |
| `discriminantDivisorHasRamifiedPrime` | [P.M73005:18–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73005.lean#L18-L40), `w138119` | [23–45](../../Edition/P/Consequences/D/DiscriminantPrimeRamification.lean#L23-L45) |
| `inertiaMovesEmbeddingAtDiscriminantDivisor` | [P.M66010:15–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M66010.lean#L15-L40), `w996765` | [20–45](../../Edition/P/Consequences/D/DiscriminantInertiaMovesEmbedding.lean#L20-L45) |

The second theorem retains the exact specification from `P.M39924`
and uses the original prime-realizing embedding, order transport,
positivity of the absolute ramification index, and inertia criterion
from `P.M19178`, `P.M02651`, `P.M93842`, and `P.M78478`, respectively.
It calls the rewritten first theorem. It is an input to
[`P.M08271:18`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08271.lean#L16-L19),
not a proof of that later bound.

The checker proves both full kernel type equalities, checks binder
visibility and declared proof use, audits axioms, and rejects reliance
on either original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/DiscriminantInertia
```
