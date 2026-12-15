# Why the logarithmic weight survives a change of prime-power base

If a height-one prime $w$ of $\mathcal O_K$ lies over the rational place
$p$, its contraction determines $p$ uniquely. Its residue degree
$f=[k(w):k(p)]$ is positive, and the residue-field cardinalities give
$N(w)=N(p)^f$.

When regrouping Dirichlet terms, suppose $a,b\ge 2$ are natural numbers
and $a^{j+1}=b^{n+1}$, with $j,n\in\mathbb N$. The complex powers have a
common base:

$$
b^{-(n+1)s}=(b^{n+1})^{-s}=(a^{j+1})^{-s}=a^{-(j+1)s}.
$$

This uses the rule for complex powers of **natural-number bases**,
not an exponent law for arbitrary complex bases. Separately, taking
real logarithms gives $(j+1)\log a=(n+1)\log b$, so the factor
$(n+1)/(j+1)$ converts $\log b$ into $\log a$. For example, when
$a=4$, $b=2$, $j=0$ and $n=1$, the common base is $4$ and the weight
identity is $2\log 2=\log 4$.

The proof applies the modern inertia-degree norm and positivity lemmas
directly, instead of ruling out degree zero by a separate absolute-norm
estimate. It then proves the two equal-power identities independently
and combines them. The original bounds on $a,b$, the positive-power
index convention, and the unrestricted complex parameters $x,s$ are
retained.

## Source and replay

These are readable proofs of three Alpöge–Anonymous–Claude results in
project-zeros
[`P.M21374:15–60`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21374.lean#L15-L60).
The [Reading Edition](../../Edition/P/Zeta/I/InducedFrobeniusSeriesOverRationals.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Uniqueness of the contraction label | `w980701`, 15–19 | 21–25 |
| Positive residue degree and norm power | `w248737`, 21–31 | 27–37 |
| Equal-power Dirichlet term | `w431042`, 33–60 | 39–66 |

The original regrouping invokes the norm formula at
[`P.M21374:119–126`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21374.lean#L119-L126)
and the logarithmic term identity at
[`P.M21374:193–198`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21374.lean#L193-L198).
This chapter does not prove that regrouping or convergence of the series.

The replay compares all three full theorem types with the Reading
Edition and checks the axioms, both branches of the equal-power
argument, and independence from the source proof module.

```sh
lake env python3 scripts/check_examples.py Notes/PrimePowerDirichletWeight
```

The companion [rational prime ideal norm note](../RationalPrimeIdealNorm/README.md) shows why the rational prime label is exactly the norm and why the lifted fibres are finite. The two notes do not import each other.
