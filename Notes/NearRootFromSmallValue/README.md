# Why does a small polynomial value force a nearby root?

Let $p$ be monic over the complex numbers, $w$ an evaluation point, and
$\delta>0$. If $|p(w)|<\delta^{\deg p}$, some root lies strictly within
distance $\delta$ of $w$.

Factor $p$ over the complex numbers and count the roots with multiplicity.
Taking norms at $w$ gives
$$
|p(w)|=\prod_r |r-w|.
$$
If every root were at distance at least $\delta$, each factor would be
at least $\delta$. There are $\deg p$ factors, so their product could not
be less than $\delta^{\deg p}$. The monic assumption is what leaves no
leading-coefficient factor. No positive-degree hypothesis is needed: the
monic degree-zero polynomial is 1, for which the strict inequality is
impossible.

For example, $(X-1)^2$ at $w=5/4$ has value $1/16$, below $(1/2)^2$.
The two equal factors in the product each come from the same root 1,
which is at distance $1/4<1/2$.

## Source and replay

[Project 04, P.M76559:23–42, `w697409`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76559.lean#L23-L42) is the
original Alpöge–Anonymous–Claude proof, also present in projects 01, 02
and 09. The [reversible Edition:28–47](../../Edition/P/Hyperbolicity/M/MonicRootLocationBounds.lean#L28-L47) names it
`exists_root_near_of_eval_lt_pow`. The reading proof separates the
factorization identity from the product lower bound. It applies the
norm of evaluation to the polynomial factorization in one step.

[P.M21594:74–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21594.lean#L74-L75) applies this lemma to a
specialized monic polynomial after making its value small at the chosen
point. This chapter does not reprove the companion Cauchy root bound,
the choice of the base point, or the lifting of the selected root.

[Proof.lean](Proof.lean) imports only Mathlib. [Check.lean](Check.lean)
compares the complete theorem type and binder modes with the unchanged
Edition and audits declaration origins, dependencies and axioms.

~~~sh
python3 scripts/check_examples.py Notes/NearRootFromSmallValue --plan
lake env python3 scripts/check_examples.py Notes/NearRootFromSmallValue
~~~
