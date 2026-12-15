# When does a zero of a resultant lift to a common root?

Let $f$ and $g$ be homogeneous forms of degree $m>0$ over $K$, and assume
the coefficient of $X_0^m$ in $f$ is one. Fix the other coordinates at
$t$ in an algebraically closed extension $L$. Write $F_t(X)$ and $G_t(X)$
for the resulting one-variable polynomials.

The coefficient of $X^m$ before specializing is homogeneous of degree
zero in the remaining variables. It is therefore the constant one, and
specialization preserves it. Neither polynomial can have degree above
$m$. Consequently $F_t$ is still monic of degree exactly $m$, although
the degree of $G_t$ may drop.

The decisive equality is

$$
\operatorname{Res}_{m,m}(F_t,G_t)
= \prod_{\alpha\in\operatorname{roots}(F_t)} G_t(\alpha).
$$

The resultant on the left is the specialization of the original
resultant, with both slots still set to $m$. The roots on the right are
counted with multiplicity. If the product is zero, one of those roots
also zeros $G_t$. Evaluating at the combined point $(\alpha,t)$ gives a
common zero of the original forms. The proof checks that last evaluation
identity on the variables, because the two maps being compared are
algebra homomorphisms.

For example, over $\mathbb C$, take $f(X,Y)=X^2-Y^2$ and $g(X,Y)=YX$.
After setting $Y=t$, $G_t$ has degree at most one, but the resultant slots
are still $(2,2)$. The product is $G_t(t)G_t(-t)=-t^4$, so at its only
zero $t=0$ the two forms have the common zero $(0,0)$.

## Source and replay

[Project 05 P.M57682:14–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M57682.lean#L14-L86)
is the original Alpöge–Anonymous–Claude proof in the [MIT source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
The project 09 copy is byte-identical. The reading proof uses the
unchanged specification from P.M39432 and simplifies the top coefficient
by recognizing a degree-zero homogeneous polynomial, rather than
checking its coefficients one at a time.

| Teaching declaration | Archive lines and original name | [Edition](../../Edition/P/Arithmetic/L/LiftingResultantZerosToCommonRoots.lean) lines |
| --- | --- | --- |
| `evalSpecializedFirstVariable` | 14–27, `w160739` | 19–32 |
| `firstVariableDegreeLe` | 29–34, `w310517` | 34–39 |
| `topFirstVariableCoefficientIsOne` | 36–54, `w848023` | 41–59 |
| `liftResultantZeroToCommonRoot` | 59–86, `w487718` | 64–91 |

[P.M90539:44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M90539.lean#L40-L45)
passes this result to its induction alongside resultant homogeneity
and ideal membership. The degree-cap helper also appears in P.M04532 under a separate namespace;
this chapter proves the common-root step only. It does not prove ideal membership, homogeneity of the resultant,
or the full induction.

The checker compares the four original types and binder modes, checks
standard axioms and the named proof steps, and excludes reuse of the
original proof module.

~~~sh
python3 scripts/check_examples.py Notes/ResultantCommonRoots --plan
lake env python3 scripts/check_examples.py Notes/ResultantCommonRoots
~~~
