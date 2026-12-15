# Spectral calculus in a positive metric

Suppose $Q$ is a real positive-definite matrix and $T^{\mathsf T}Q=QT$.
The matrix $T$ is self-adjoint for the metric defined by $Q$, not
necessarily for the usual dot product. The proof constructs a basis
with
$$
P P'=I,\qquad Q=(P')^{\mathsf T}P',\qquad T=P\,\operatorname{diag}(d)\,P'.
$$
In this basis, a function $f$ of the matrix means applying $f$ to
each eigenvalue: $F(f)=P\operatorname{diag}(f(d))P'$.

1. **Remove the metric.** Take the symmetric positive square root
   $S=Q^{1/2}$. The relation $T^{\mathsf T}Q=QT$ makes $STS^{-1}$
   symmetric. Apply the ordinary spectral theorem to it, then use
   $P=S^{-1}U$ and $P'=U^{\mathsf T}S$ for the orthogonal eigenbasis $U$.
2. **Evaluate on the spectrum.** The finite set of entries of $d$
   is all that $F(f)$ sees. The two inverse basis changes cancel in
   products. Each transformed coordinate vector witnesses the
   corresponding eigenvalue.
3. **Keep the metric in positivity statements.** The key equality is
   $QF(f)=(P')^{\mathsf T}\operatorname{diag}(f(d))P'$. This is a
   congruence, so positive values of $f$ on the spectrum give positive
   definiteness of $QF(f)$. Transposing gives self-adjointness in
   the metric. Similarity and diagonal formulas give the exponential
   and trace fields of the original bundle.

For example, $Q=\operatorname{diag}(4,1)$ makes
$T=\begin{pmatrix}0&1\\4&0\end{pmatrix}$ self-adjoint in that metric.
The change by $S=\operatorname{diag}(2,1)$ turns it into the symmetric
matrix $\begin{pmatrix}0&2\\2&0\end{pmatrix}$.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-zilber-pink P.M73942](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M73942.lean)
is in part 14 and is byte-identical to project-01 P.M73942 in part 2.
The [reading edition](../../Edition/P/PureShimura/S/SpectralCalculusForQSymmetricMatrices.lean)
provides the unchanged bundle type `RestIndex`, originally `w609625`
(archive 9–18, Edition 15–24).

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `diagonalizeInPositiveMetric` | 20–38, `w450089` | 26–44 |
| `functionalCalculusInPositiveMetric` | 40–71, `w240553` | 46–77 |

Two direct uses are the [trace of the square](../../Edition/P/PureShimura/C/CongruenceReductionAndTraceArguments.lean#L28-L31)
(P.M82393:22–25), where diagonalization exposes a sum of squares,
and [the eigenvalue bound in the Cartan–sl₂ argument](../../Edition/P/PureShimura/C/CartanInvolutionSl2Decomposition.lean#L43-L46)
(P.M31669:37–40), which uses the existence of the calculus. Those
applications and the later spectral-projection theorems are not
translated here.

The checker compares both exact types with the reversible Edition
theorems, checks the standard axiom allowlist and named proof inputs,
and permits just the original bundle and its constructor in the
calculus proof's original-module dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/PositiveMetricSpectralCalculus
```
