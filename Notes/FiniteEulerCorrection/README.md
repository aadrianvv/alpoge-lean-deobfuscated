# From a finite Euler correction to its prime-power series

A finite set $S$, integers $N_i\ge 2$, and coefficients $|a_i|\le 1$
on $S$ give the product

$$
E(s)=\prod_{i\in S}(1-a_i N_i^{-s}).
$$

Differentiability itself needs no coefficient bound: the retained theorem
assumes only $N_i\ge 2$ on $S$. The same local quantity $x_i=a_iN_i^{-s}$
controls the bounds and the derivative. If $\operatorname{Re}s>0$, then
$|x_i|\le N_i^{-\operatorname{Re}s}<1$, so $1-x_i\ne 0$.
This strict boundary matters: with a single $N_i=2$, $a_i=1$ and
$s=0$, the factor vanishes. For the size estimates:

- On $\operatorname{Re}s\ge 0$, each factor has norm at most $2$, so
  $|E(s)|\le 2^{|S|}$.
- On $\operatorname{Re}s\ge 2$, each $|x_i|\le 2^{-2}=1/4$. The reverse
  triangle inequality gives $|1-x_i|\ge 3/4$, so
  $|E(s)|\ge (3/4)^{|S|}$. Equality is possible for one factor with
  $a_i=1$, $N_i=2$, $s=2$.

## Where the sign and the index come from

Differentiate $1-a_iN_i^{-s}$: the minus from the factor and the minus
from differentiating $-s$ cancel. The logarithmic derivative of the factor
is therefore

$$
\frac{x_i\log N_i}{1-x_i}
=\sum_{j=0}^{\infty}a_i^{j+1}\log N_i\;N_i^{-(j+1)s}.
$$

The first $x_i$ shifts the exponent to $j+1$. The Lean proof first gets
the sum of the factor logarithmic derivatives. It then proves that each
geometric fibre is absolutely summable and combines the fibres by
Fubini over the finite set $S$. The archived proof instead extends each
fibre by zero on the product index and adds those extensions.

## Source and replay

This is a readable proof of the Alpöge–Anonymous–Claude argument in
project-zeros
[`P.M38486:11–137`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M38486.lean#L11-L137).
The [Reading Edition](../../Edition/P/Zeta/F/FiniteEulerProductAnalyticProperties.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Product definition | `w746702`, 11–12 | 17–18 |
| Four local norm and nonvanishing estimates | `w291460`, `w852535`, `w229751`, `w680365`, 16–37 | 22–43 |
| Complex differentiability | `w787103`, 39–45 | 45–51 |
| Nonvanishing when `0 < s.re` | `w456394`, 47–51 | 53–57 |
| Upper and positive lower bounds | `w650251`, `w607272`, 53–81 | 59–87 |
| Series for `deriv E s / E s` | `w632003`, 83–137 | 89–143 |

The ramified correction argument specializes these arbitrary finite sets,
bases and coefficients to primes over the ramified rational primes in
[`P.M55677:82–88`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M55677.lean#L82-L88).
The chapter does not prove that arithmetic specialization or the
later combination with the unramified series.

The replay compares the full product definition and the nine theorem
types with the imported Reading Edition, checks the axioms and actual
proof-use of the named steps, and rejects dependence on the original
proof module.

```sh
lake env python3 scripts/check_examples.py Notes/FiniteEulerCorrection
```
