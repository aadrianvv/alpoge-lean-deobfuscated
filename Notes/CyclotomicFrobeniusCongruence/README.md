# Why the cyclotomic automorphism becomes a power map modulo a prime

Let $R=\mathbb Z[\zeta_p]$ be the subring of $\mathbb C$ generated
by the archived root $\zeta_p$, and let $\ell$ be prime. Suppose the
given automorphism $\sigma$ satisfies
$\sigma(\zeta_p)=\zeta_p^\ell$. The original conclusion is

$$
\sigma(c)-c^\ell=\ell r\quad\text{for some }r\in R\quad(c\in R).
$$

1. **Restrict to the generated ring.** The image of the generator is in
   $R$, so $\sigma$ sends $R$ into itself.
2. **Compare after reduction.** Write $\pi:R\to R/(\ell)$ for reduction.
   In the quotient, the binomial error in $(a+b)^\ell$ is a multiple of
   $\ell$ and vanishes. Thus $u\mapsto u^\ell$ is a ring map there.
   The two ring maps $\pi\circ\sigma|_R$ and $c\mapsto\pi(c)^\ell$ agree on
   $\zeta_p$. The elements on which they agree form a subring, so the
   agreement extends to all of $R$.
3. **Read the difference in the original ring.** The decisive identity is
   $\pi(\sigma(c))=\pi(c)^\ell=\pi(c^\ell)$. Its difference lies in
   $\ker\pi=(\ell)$, which gives the required $r$ in $R$.

For example, when $\ell=2$ and $\sigma(\zeta_p)=\zeta_p^2$, at
$c=1+\zeta_p$ the difference is
$1+\zeta_p^2-(1+\zeta_p)^2=-2\zeta_p$. The quotient argument explains why
there is such a cyclotomic-integer multiple for every $c$, without
keeping a separate witness at each ring operation. It does not require
powering to be additive in $\mathbb C$, or the quotient to be a field.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
The public statement `w499566` is
[project-04 P.M35728:23–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35728.lean#L23-L59);
the project 06 and 07 archives contain the same bytes. It is
[`cyclotomic_frobenius_congruence` at Edition lines 28–64](../../Edition/P/Consequences/C/CyclotomicIntegersFrobeniusCongruence.lean#L28-L64).
The earlier binomial helper (archive lines 11–18) is used as motivation
for the quotient map, not reused as a proof dependency.

[`P.M89716:95`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89716.lean#L91-L100)
applies this to a coefficient of a modular series. That application and
the existence of the given automorphism are not part of this example.

The checker compares the exact theorem type and binder visibility with
the reading edition, checks standard axioms and the quotient/generator
steps, and rules out dependence on the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/CyclotomicFrobeniusCongruence
```
