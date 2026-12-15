# Why does a p-adic unit exponent separate nearby roots of unity?

Fix an absolute value $v$ with the ultrametric inequality. Suppose
$\zeta^n=\eta^n=1$, $v(n)=1$, and $v(\eta-\zeta)<1$. Each root has
absolute value one, and their quotient $u=\eta/\zeta$ satisfies
$v(u-1)<1$ and $u^n=1$. The sum $G_k=1+u+\cdots+u^{k-1}$
has $v(G_k)\le1$, because every summand has absolute value one.
Then the decisive calculation is

$$
u^k-1=(u-1)G_k,\qquad
v(G_n-n)
=v\!\left(\sum_{k<n}(u^k-1)\right)
\le v(u-1)<1=v(n).
$$

Thus $v(G_n)=1$: adding a term of strictly smaller absolute value cannot
change $v(n)$. Since $(u-1)G_n=u^n-1=0$ and $G_n\ne0$, we get
$u=1$ and $\eta=\zeta$. The Lean proof uses the same finite-sum bound
twice, first on the powers and then on the differences from one.
The statement preserves the original conditional closeness hypothesis
$v(\zeta)\le1\Rightarrow v(\eta-\zeta)<1$.

For an embedding $e:F\to\overline{\mathbb Q}_p$, the first proof pulls
back $v(x)=\|e(x)\|$. A natural number has the same norm in $F$ via $e$
as in $\mathbb Q_p$. So $p\mid n$ gives $\|e(n)\|<1$, whereas
$p\nmid n$ gives $v(n)=1$, exactly what the second proof needs. The last
condition matters: in $\mathbb Q_2$ the two square roots $1$ and $-1$
are distance $1/2$ apart, but the exponent $2$ is not a unit.

## Source and replay

These are readable proofs of two Alpöge–Anonymous–Claude passages in
project-01. The [ground-field use](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M07222.lean#L74-L89)
constructs the absolute value at line 76 and separates the roots at
lines 87–89. This chapter does not prove that the local Galois action
lands in that situation or establish a ground-field or regulator bound.

| Role | Archive | Reading Edition |
| --- | --- | --- |
| Pull back the p-adic norm and classify natural exponents | [P.M18145:20–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M18145.lean#L20-L28), `w031609` | [ExceptionalPrimesAndDiscriminantBounds:25–33](../../Edition/P/Heights/E/ExceptionalPrimesAndDiscriminantBounds.lean#L25-L33) |
| Separate nearby roots at a unit exponent | [P.M80873:6–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M80873.lean#L6-L41), `w579535` | [RootsOfUnityAndAckermannHeightEstimates:11–46](../../Edition/P/Heights/R/RootsOfUnityAndAckermannHeightEstimates.lean#L11-L46) |

The replay compares both complete theorem types in the kernel, audits
binder modes and allowed axioms, and checks that the teaching proofs
use the indicated norm and geometric-sum steps without the original
proof code.

~~~sh
lake env python3 scripts/check_examples.py Notes/PrimeToPUnity
~~~
