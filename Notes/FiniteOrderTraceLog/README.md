# Why a trace series gives a local inverse determinant

Let $A$ be an endomorphism of a finite-dimensional complex vector space.
If $A^n=1$ for some $n\ge1$ and $|z|<1$, the series

$$
w=\sum_{k\ge1}\operatorname{tr}(A^k)\frac{z^k}{k}
$$

converges and satisfies $\exp(w)=\det(1-zA)^{-1}$.

1. **Find an eigenbasis.** The polynomial $X^n-1$ annihilates $A$
   and has no repeated roots. Its eigenspaces span the space. On the
   eigenline for $\lambda_i$, the identity $A^n=1$ gives
   $\lambda_i^n=1$. Thus each $z\lambda_i$ is still in the open unit
   disk, even though no operator-norm bound on $A$ is assumed.
2. **Apply the scalar log series.** For each $i$, the scalar series
   sums to $-\log(1-z\lambda_i)$. Sum those identities over the
   finite eigenbasis. The power trace is
   $\operatorname{tr}(A^k)=\sum_i\lambda_i^k$.
3. **Exponentiate, then multiply.** Each term exponentiates to
   $(1-z\lambda_i)^{-1}$, since these factors are nonzero. Their
   product is the inverse determinant by diagonalization. The proof
   never identifies $w$ with a principal logarithm of the determinant
   or uses a logarithm-of-a-product rule.

For instance, take $A=\operatorname{diag}(1,-1)$. Odd powers have
trace zero, and even powers have trace two. The series is then
$\sum_{m\ge1}(z^2)^m/m$, whose exponential is $1/(1-z^2)$, the
product of the two eigenline factors.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-zeros P.M41335](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M41335.lean) is in part 12.
The [reading edition](../../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean)
contains the same two public statements.

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `matrixInEigenbasisIsDiagonal` | 21–30, `w791809` | 27–36 |
| `finiteOrderEigenbasis` | 37–54, extracted | 43–60 |
| `powersOnEigenvector` | 55–59, extracted | 61–65 |
| `sumScalarLogarithms` | 67–69, 78–87, extracted | 73–75, 84–93 |
| `finiteOrderTraceLogGivesInverseDeterminant` | 32–87, `w377328` | 38–93 |

The rewrite separates the scalar analytic argument from its eigenbasis
calculation. The actual consumer is P.M81545:63–64, [the local Artin Euler
factor](../../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L63-L70).
There $A$ is the Frobenius action used in the original construction,
and $z=(Nv)^{-s}$. This example does not prove that representation
identification, the global Euler-product identity, or Artin holomorphy.

The proof imports only Mathlib. The checker compares both public types
with the actual reading-edition proofs, checks standard axioms and the
named proof steps, and rules out dependence on the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/FiniteOrderTraceLog
```
