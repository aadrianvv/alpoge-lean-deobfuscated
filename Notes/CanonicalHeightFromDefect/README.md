# How does an approximate height give an exact quadratic limit?

Suppose a real-valued height $h$ on an abelian group has defect

$$
\left|h(a+b)+h(a-b)-2h(a)-h(b)-h(-b)\right|\le C.
$$

Put $E(a)=(h(a)+h(-a))/2$ and $O(a)=(h(a)-h(-a))/2$.
Averaging the defects at $(a,b)$ and $(-a,-b)$ shows that the
parallelogram defect of $E$ is at most $C$. Subtracting the
opposite-pair defects and swapping $a,b$ shows that the additivity
defect of $O$ is at most $C$.

Evaluating the even defect at $(0,0)$ and then at $(a,a)$ gives
$|E(0)|\le C/2$ and $|E(2a)-4E(a)|\le 3C/2$. The decisive estimate is

$$
\left|4^{-k-1} E(2^{k+1}a)-4^{-k}E(2^k a)\right|
\le \frac{3C}{8}\,4^{-k}.
$$

The geometric sum of these errors is $C/2$. Thus the dyadic sequence
converges to $q(a)$ with $|E(a)-q(a)|\le C/2$. The scaled
parallelogram defect tends to zero, so $q$ satisfies the exact law,
and the law gives $q(na)=n^2q(a)$.

Why does this identify the limit along **all** natural multiples?
The even-part error stays bounded at $na$. Meanwhile
$|O(na)|\le n(|O(a)|+C)$, so after division by $n^2$ the odd part
vanishes. This proves $h(na)/n^2\to q(a)$ without assuming $h$ is even
or nonnegative. For example, on $\mathbb Z$ take $h(a)=a^2+a+3$.
Then $C=6$, $q(a)=a^2$, and the even-part discrepancy
$|h(a)+h(-a)-2q(a)|=C$ reaches the bound.

The second theorem retains the separate hypothesis $h\ge0$, proves
that the canonical choice of the limit is nonnegative, and preserves
the archive's stated $4C$ bound.

## Source and replay

These are readable proofs of the Alpöge–Anonymous–Claude results in
project-01 [P.M35981:6–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M35981.lean#L6-L100).
The [Reading Edition](../../Edition/P/AdditionalResults/Q/QuadraticLimitFromBoundedDefect.lean)
has exactly these two interfaces:

| Role | Archive | Reading Edition |
| --- | --- | --- |
| General quadratic limit from bounded defect | P.M35981:6–93, `w249175.P.w333723.v537254` | 11–98 |
| Canonical choice for a nonnegative height | P.M35981:94–100, `w249175.P.w914363` | 99–105 |

The limit definition is project-01
[P.M62711:37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M62711.lean#L37);
[P.M70010:143–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M70010.lean#L143-L144)
uses the second theorem to supply the canonical-height construction.
This example does not prove the surrounding arithmetic bounds or the
Lang–Silverman theorem.

~~~sh
lake env python3 scripts/check_examples.py Notes/CanonicalHeightFromDefect
~~~

The replay compares both complete theorem types and the limit
definition in the kernel. It also checks binder modes, standard
axioms, and use of the dyadic, odd-growth and canonical-choice steps.
