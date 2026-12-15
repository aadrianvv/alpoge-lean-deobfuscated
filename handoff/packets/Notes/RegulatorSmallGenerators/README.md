# How do short lattice rows give one multiplier for every generator?

Let $q$ be a nonnegative quadratic height and $P_1,\ldots,P_r$ an
integer-linearly independent family. The symmetric pairing

$$
\beta(a,b)=\frac{q(a+b)-q(a)-q(b)}{2}
$$

is additive in both arguments. One way to see the key step is to
subtract the parallelogram law for $b,c$ from the law for $a+b,c$.
This gives the midpoint equation for $\beta(a,\cdot)$. At $b=0$ it
gives oddness; swapping $b,c$ in the two midpoint equations then
cancels the odd terms and gives additivity. Consequently the Gram
matrix $G=(\beta(P_i,P_j))$ satisfies

$$
n^{\mathsf T}G n=q\!\left(\sum_i n_i P_i\right).
$$

A nonzero integer combination of the independent $P_i$ is not
torsion. Thus a height gap $1\le B q(a)$ on nontorsion points gives
$1/B$ as a lower bound for $n^{\mathsf T}G n$ on nonzero integer
vectors.

## From the product of row heights to one multiplier

The independent-lattice-vector estimate is an **input**. Applied to
$G$, it gives an integer matrix $A$ with $\det A\ne0$ whose row points
$R_j=\sum_i A_{ji}P_i$ satisfy
$\prod_j q(R_j)\le r^r\det G$. Each $Bq(R_j)$ is at least one.
Their product is at most $(Br)^r\det G$, so both the product's lower
bound of one and the same upper bound for **each** factor follow.
Thus every $R_j$ lies in the sublevel set at
$t=(Br)^r\det G/B$.

The decisive identity keeps the same multiplier for all $i$:

$$
(\det A) P_i=\sum_j (\operatorname{adj}A)_{ij} R_j.
$$

For example, the rows $(2,1)$ and $(1,2)$ give
$3P_1=2R_1-R_2$ and $3P_2=2R_2-R_1$. In general, changing the sign
if necessary gives the common positive multiplier $|\det A|$.
The conclusion is that these multiples are in the subgroup generated
by small-height points, not that the original $P_i$ belong to the
sublevel set or that the rows form an integer basis.

## Source and replay

These are readable proofs of the Alpöge–Anonymous–Claude results in
project-01 [P.M30313:8–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M30313.lean#L8-L92).
The [Reading Edition](../../Edition/P/Heights/Q/QuadraticPolarizationAndSmallGenerators.lean)
source lines are offset by five.

| Role | Archive lines and declaration |
| --- | --- |
| Biadditive polarization | 8–33, `w799124.w747341` |
| Gram form evaluates the height | 35–41, `w799124.v489398` |
| Nonzero combination is nontorsion | 43–48, `w799124.v456095` |
| Product bound and adjugate recovery | 50–75, `w799124.fin` |
| Regulator and generation from the supplied vector bound | 79–92, `w249175.P.v675756` |

[P.M70010:222–225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M70010.lean#L222-L225)
supplies the lattice input for the assembly.
[P.M07222:98–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M07222.lean#L98-L102)
uses the same multiplier to transfer generation to a height sublevel
set. This chapter does not prove the lattice input, the height gap, or
the full Lang–Silverman theorem.

~~~sh
lake env python3 scripts/check_examples.py Notes/RegulatorSmallGenerators
~~~

The replay compares all five theorem types and three definition values
in the kernel. It also checks binder modes, standard axioms, and the
actual use of the Gram calculation, the lattice premise and the adjugate.
