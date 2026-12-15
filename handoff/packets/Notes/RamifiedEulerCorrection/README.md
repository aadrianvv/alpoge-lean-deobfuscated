# Why do discriminant primes contribute just one finite Euler correction?

For a finite Galois extension $M/\mathbb Q$, split the rational prime-power
terms according to whether the **prime** $p$ divides $\operatorname{disc} M$.
An exponent does not change this test. In the first step, $\varphi$ is any
function on the Galois group. Write $A_\varphi(v,k)$ for the original
Frobenius average, with $p=Nv$ and $k=j+1\ge 1$. The common term is

$$a(v,j;s)=A_\varphi(v,j+1)\log p\;p^{-(j+1)s}.$$

## 1. Restrict to the unramified terms

The original Frobenius series is indexed by $(p,k)\in\mathbb N^2$. The
injection $(v,j)\mapsto(Nv,j+1)$ has precisely the prime, positive-exponent
pairs as its image. Every term outside that image is already zero.
On the image the sum over labels $\sigma$ is finite and each $c$ occurs for
exactly one label, $\sigma=c^k$:

$$
\sum_\sigma\varphi(\sigma)\sum_{c:\,c^k=\sigma}\mathrm{share}(c,p)
=\sum_c\mathrm{share}(c,p)\varphi(c^k).
$$

For $p\nmid\operatorname{disc}M$ this is the unramified Frobenius average.
For $p\mid\operatorname{disc}M$ the existing share is zero.

## 2. Extend the finite correction by zero

For a subgroup $H$ and a character $\psi$, take the supplied Hecke
realization $\chi$ over the fixed field $K=M^H$. Let $T$ be the finite set of
primes of $K$ above rational primes dividing $\operatorname{disc}M$. The
witness is

$$E(s)=\prod_{w\in T}\bigl(1-\chi(w)(Nw)^{-s}\bigr).$$

On this finite set, the inertia average identifies the local coefficient
with $\chi(w)^{j+1}$. The logarithmic-derivative series of $E$ therefore
has the Frobenius coefficients on $T$ and is zero off $T$. The proof uses
the same support lemma as before, now extending along the inclusion
$T\times\mathbb N\hookrightarrow\{\text{primes of }K\}\times\mathbb N$.
The existing induction identity returns this series to rational primes.

## 3. Add the complementary masks

At each pair $(v,j)$, one of the two masks contributes $a(v,j;s)$ and the
other contributes zero. If $\mathcal L_\varphi$ denotes the original Artin
**logarithmic series**, its derivative is minus the sum of these terms.
For the induced character and $\Re s>1$ this gives
$\sum_\sigma\varphi(\sigma)F_\sigma(s)
=-\mathcal L_\varphi'(s)-E'(s)/E(s)$.

The finite factor is entire, nonzero on $\Re s>0$, bounded on $\Re s\ge0$,
and bounded away from zero on $\Re s\ge2$. The argument retains the
original Hecke-realization hypothesis. It does not construct such a
realization or continue a series beyond its stated half-plane.
The later [log-derivative decomposition](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M78042.lean#L191-L200)
uses this construction to choose one correction for each subgroup and character.

## Source and replay

From project-zeros of Alpöge, Anonymous and Claude:

| Original span and name | Readable theorem in [Proof.lean](Proof.lean) |
| --- | --- |
| [P.M55677:26–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L26-L64), `w382986` | `sumOfUnramifiedTerms` |
| [P.M55677:66–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L66-L117), `w082812` | `existsRamifiedEulerFactor` |
| [P.M55677:122–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L122-L139), `w701598` | `inducedSeriesFromEulerCorrection` |

The [reversible Edition source](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/efefbbd2a8412928ebe6e649964f1e05a4f5bcb9/Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L32-L145)
is imported only by [Check.lean](Check.lean). The later conjugation
argument `P.M55677:141–162` is outside this chapter. Earlier Edition results are
inputs: absolute convergence, norm indexing and finiteness, the local
Frobenius averages, the finite Euler product calculation, induction to
rational primes, and differentiation of the Artin logarithmic series.
The checker compares the three full types and declaration binders and
checks the data owners and dependencies, including that neither mask
nor the final identity uses a proof from the original module.

```sh
lake env python3 scripts/check_examples.py Notes/RamifiedEulerCorrection
```
