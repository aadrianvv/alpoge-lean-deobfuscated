# How does a fibre bound give a holomorphic area bound?

Let `f` be holomorphic on an open neighborhood of a measurable set `S`
in the complex plane. Suppose `f(S)` lies in the closed unit disk, and
every finite subset of any one fibre in `S` has size at most `n`.
Then the integral of `‖f′‖²` over `S` is at most `nπ`.

First discard the critical points, whose contribution is exactly zero.
The complex inverse function theorem gives an injective neighborhood of
each remaining point. Take a countable cover and assign each point to its
first chart, forming disjoint measurable pieces $P_m$ of the regular
part.

Complex multiplication by `f′(x)` has real determinant `‖f′(x)‖²`.
Changing variables on each injective piece gives the decisive identity:
$$
\int_S |f'(x)|^2\,dA(x)
 = \sum_m \operatorname{area}(f(P_m))
 = \int_{\mathbb C}\sum_m \mathbf 1_{f(P_m)}(w)\,dA(w).
$$
The image pieces need not be disjoint. At a point in several images,
choose one preimage in each corresponding source piece. Those preimages
are distinct because the source pieces are disjoint. So the indicator
sum is at most `n` on the unit disk and zero outside it.

For example, the map `z ↦ z²` on the unit disk has at most two points in
each fibre, and its squared derivative integrates to `2π`, attaining
the bound.

## Source and replay

This is a readable proof of the original Alpöge–Anonymous–Claude theorem
[project-02 P.M91308:33–134, `w271763`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M91308.lean#L33-L134).
The [Reading Edition theorem `lintegral_deriv_sq_le_mul_pi`](../../Edition/P/GeometricBounds/H/HolomorphicAreaBoundByMultiplicity.lean#L38-L139)
has the same finite-fibre and unit-disk hypotheses. The rewrite separates
the injective partition and the fibre count and uses an exact
critical/regular decomposition before bounding multiplicity.

The projective-area reduction calls the theorem for two coordinate
ratios in [P.M92368:159–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M92368.lean#L159-L162).
This example does not prove that reduction or a general weighted area
formula.

The proof imports only Mathlib. The checker compares the complete theorem
type with the actual Reading Edition, checks the standard axioms and the
partition, Jacobian and fibre-count steps, and checks that the teaching
proof does not use the original proof module. It uses ordinary imports
because the original is a legacy Lean file.

```sh
lake env python3 scripts/check_examples.py Notes/HolomorphicAreaMultiplicity
```
