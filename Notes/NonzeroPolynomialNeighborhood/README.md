# Why can't a nonzero polynomial vanish on an entire neighborhood?

A nonzero complex polynomial in finitely many variables has a nonzero
value in every neighborhood of every point. The point at the center
may itself be a zero.

The product topology lets us find a box inside the neighborhood.
Each side of the box is a neighborhood of a complex coordinate, so
each side contains infinitely many values. If the polynomial vanished
on the entire neighborhood, it would vanish at every point of the box.
The polynomial identity theorem on a product of infinite sets then
says the polynomial is zero, a contradiction.

The reading proof uses the product neighborhood directly, instead of
choosing a ball of one common radius. This separates the topological
choice of a box from the algebraic identity test.

## Source and replay

[Project 04, P.M04752:7–15, `w154765`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04752.lean#L7-L15) is the
original Alpöge–Anonymous–Claude proof, also present in projects 01, 02
and 09. The [reversible Edition:13–21](../../Edition/P/Hyperbolicity/N/NonzeroPolynomialNearPoint.lean#L13-L21) names it
`exists_near_eval_ne_zero`.

[P.M21594:62–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21594.lean#L62-L76) first chooses a nearby base point
away from the zero set of the base divisor (line 73), then uses the
small value of a specialized monic polynomial to select a nearby root.
This chapter proves the base-point avoidance only, not the root
selection or the lifting of that root.

[Proof.lean](Proof.lean) imports only Mathlib. [Check.lean](Check.lean)
compares the complete theorem type and binder modes with the unchanged
Edition and audits declaration origins, dependencies and axioms.

~~~sh
python3 scripts/check_examples.py Notes/NonzeroPolynomialNeighborhood --plan
lake env python3 scripts/check_examples.py Notes/NonzeroPolynomialNeighborhood
~~~
