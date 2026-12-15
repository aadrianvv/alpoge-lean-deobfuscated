# How does a small height ball control every larger one?

Let $q$ be a nonnegative quadratic height on an abelian group. It scales
as $q(na)=n^2q(a)$, satisfies the parallelogram identity, and is unchanged
by adding torsion. Suppose the tiny ball $Bq(a)\le 1$ has at most $B$
points. A subgroup of rank at most $r$ then has at most

$$
B\left(\left\lfloor\sqrt{4B^3t}\right\rfloor+1\right)^r
$$

points of height at most $t$. Finite generation of the *whole subgroup*
is not assumed.

First, a point $a$ of infinite order satisfies $B^3q(a)\ge 1$.
Otherwise $0,a,\ldots,Ba$ would be $B+1$ distinct points in the tiny ball.
Next set $N=\lfloor\sqrt{4B^3t}\rfloor+1$. Work with a finite sample,
take the subgroup it generates, remove torsion, and reduce its free
coordinates modulo $N$. The rank bound gives at most $N^r$ colors.

For two points $a,b$ of the same color, the residue map gives
$a-b=Nc+\text{torsion}$. The decisive identity and bound are

$$
N^2q(c)=q(a-b)
      =2q(a)+2q(b)-q(a+b)\le 4t.
$$

If $c$ had infinite order, the height gap would imply
$N^2\le B^3N^2q(c)\le 4B^3t<N^2$. The strict inequality is why the
modulus uses the square root **plus one**, not just the square root.
So $c$ is torsion and $q(a-b)=0$. Subtracting a fixed member of each
nonempty color class injects that class into the tiny ball. Multiply the
$B$ places per class by the number of colors, then pass from finite
samples to the whole set.

## Source and replay

[Project 01 P.M53558:6–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M53558.lean#L6-L85)
is the original Alpöge–Anonymous–Claude argument in the
[MIT source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
The reading proof isolates the same-color height calculation rather than
hiding it inside the cardinality argument.

| Teaching declaration | Archive lines and original name | [Edition](../../Edition/P/Heights/C/CountingSubgroupPointsModN.lean) lines |
| --- | --- | --- |
| `finiteResiduesModuloTorsion` | 6–16, `w240283` | 11–21 |
| `colourFiniteSample` | 19–29, `v500975` | 24–34 |
| `encardLeFromFiniteSubsets` | 31–38, `fin` | 36–43 |
| `nontorsionHeightGap` | 42–53, `low` | 47–58 |
| `boundedHeightCount` | 55–85, `w361913` | 60–90 |

[P.M92066:6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M92066.lean#L4-L6)
supplies the last two statements to the Lang–Silverman height argument.
The tiny-ball bound and the quadratic-height laws are retained
hypotheses; this does not prove the conjecture or the arithmetic
estimate for the tiny ball.

The replay compares all five full types and binder modes, checks standard
axioms and the named proof steps, and excludes reuse of the original
proof module.

~~~sh
python3 scripts/check_examples.py Notes/QuadraticHeightResidueCount --plan
lake env python3 scripts/check_examples.py Notes/QuadraticHeightResidueCount
~~~
