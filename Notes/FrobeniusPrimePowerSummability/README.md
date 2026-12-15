# Why the Frobenius prime-power series converges for Re s > 1

Let $G=\operatorname{Gal}(M/\mathbb{Q})$, let $u=\operatorname{Re}(s)>1$,
and fix the target $\sigma\in G$. The logarithmic-series term indexed by a
prime $p$ and a positive exponent $j$ has a factor $\log p$, a sum of
Frobenius shares over $c^j=\sigma$, and the complex power $p^{-js}$.
The useful comparison is the **product** bound

$$
\bigl\|F_\sigma(p,j;s)\bigr\|
\;\le\;
\bigl(2|G|(\log p)p^{-u}\bigr)\,(1/2)^j.
$$

1. **Count before taking the norm.** Each share is in $[0,1]$:
   deleting the Frobenius condition injects the counted primes into all
   primes above $p$. Hence the sum over $c^j=\sigma$ is nonnegative
   and at most $|G|$. The proof uses the original totalized share
   definition, which is zero outside its prime/unramified branch.
2. **Keep the first prime-decay factor.** Since $p\ge 2$ and $u\ge 1$,
   $p^{-u}\le 1/2$. For $j\ge 1$, expand
   $p^{-ju}=p^{-u}(p^{-u})^{j-1}$, and bound only the last $j-1$
   factors, obtaining $p^{-u}(1/2)^{j-1}=2p^{-u}(1/2)^j$.
   The first factor is what leaves a summable weight in $p$.
   This inequality would fail at $p=3$, $u=1$, $j=0$:
   the proposed upper bound would be $2/3$ for a term of size $1$.
   The actual series term is zero at $j=0$, so no estimate there is needed.
3. **Spend only half the gap above 1.** Put $\varepsilon=(u-1)/2$.
   The bound $\log p\le p^\varepsilon/\varepsilon$ leaves the
   exponent $\varepsilon-u=-(u+1)/2<-1$. This gives the prime-variable
   majorant even after summing over **all** natural numbers. The exponent
   variable is a geometric series. The strict assumption $u>1$ is
   needed for this comparison; the chapter makes no divergence claim
   on the boundary.

The proof separates the filtered share count, the pointwise norm bound,
and summability of the product. Its final step is a norm comparison,
not an Euler-product, derivative, continuation, or zero-free theorem.

## Source and replay

This is a readable proof of the Alpöge–Anonymous–Claude argument in
project-zeros
[`P.M90468:15–110`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M90468.lean#L15-L110).
The [Reading Edition](../../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Share is nonnegative | `w014751`, 15–17 | 20–22 |
| Share is at most one | `w504156`, 19–34 | 24–39 |
| Logarithm times prime decay is summable | `w947522`, 36–51 | 41–56 |
| Prime powers admit a geometric bound | `w942711`, 53–66 | 58–71 |
| Frobenius prime-power terms are summable | `w527790`, 70–110 | 75–115 |

The proof uses the genuine definitions of the share
([`P.M29208:50–55`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M29208.lean#L50-L55))
and prime-power term
([`P.M98670:16–19`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M98670.lean#L16-L19)).
The next argument uses summability to take a finite linear combination of
these series with arbitrary weights $\phi(\sigma)$
([`P.M55677:26–34`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L26-L34)).
That summation and the ramified correction are separate from this chapter.

The replay compares all five full theorem types against the corresponding
Reading Edition declarations and checks the axioms, the proof’s use of the
comparison estimates, and independence from the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/FrobeniusPrimePowerSummability
```
