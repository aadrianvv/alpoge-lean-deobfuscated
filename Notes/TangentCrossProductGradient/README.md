# Why is the tangent cross product a gradient multiple?

Let $G$ define a homogeneous plane curve, let $z$ be a point of the
curve, and let $y$ be a tangent direction linearly independent of $z$. Writing
$g=\nabla G(z)$ and $w=z\times y$, the proof separates the two reasons
for orthogonality:

$$
g\cdot z=\deg(G)G(z)=0,\qquad
g\cdot y=0.
$$

The first is Euler's homogeneous identity; the second is the tangent
condition. Logarithmic smoothness supplies a nonzero partial derivative
after embedding the point in an algebraic closure, and evaluation
commutes with this embedding. Thus $g\ne0$ already over the original
field. Neither orthogonality identity requires division by the degree.

The triple-product identity gives $g\times w=0$. Each of its three
coordinates is a two-by-two minor of the pair $(g,w)$, so
$g_k w_j=g_j w_k$ for every pair $(k,j)$. Choose one coordinate with $g_k\ne0$:

$$
w_j=\frac{w_k}{g_k}\,g_j\qquad\text{for every }j.
$$

This makes the coefficient explicit. It is nonzero because independence
of $z$ and $y$ gives $w\ne0$. For example, over $\mathbb Q$ with no
logarithmic coordinates, the line $G=2X_2$ with $z=(1,0,0)$ and
$y=(0,1,0)$ gives $w=(0,0,1)$ and
$g=(0,0,2)$, so the coefficient is $1/2$. This uses the algebraic
dot and cross products, not a Euclidean positivity argument.

## Source and replay

These are five Alpöge–Anonymous–Claude results from project-05
[P.M23165:11–62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M23165.lean#L11-L62),
with a byte-identical [project-09 copy](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-09/src/P/M23165.lean#L11-L62).
The [Reading Edition](../../Edition/P/Arithmetic/T/TangentCrossProductGradientPlaneCurve.lean)
spans are:

| Role | Original declaration and lines | Reading Edition lines |
| --- | --- | --- |
| Recover a nonzero scalar from a normal | `w886194`, 11–25 | 16–30 |
| Descend nonvanishing of the gradient | `w866290`, 27–42 | 32–47 |
| Orthogonality to the point by Euler's identity | `w822211`, 44–49 | 49–54 |
| Orthogonality to the given tangent | `w999976`, 51–54 | 56–59 |
| Assemble the gradient-multiple statement | `w121068`, 58–62 | 63–67 |

The final result is used in the original [P.M28909:14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M28909.lean#L14)
as the tangent-gradient input to the plane-curve height argument. This
chapter does not prove that height bound or the other shear estimates.

The check imports the actual Reading Edition declarations and compares
all five full types by kernel equality. It also checks binder modes,
universes, declaration origins, standard axioms, and proof-body
independence from the original module.

    lake env python3 scripts/check_examples.py Notes/TangentCrossProductGradient
