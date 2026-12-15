# Why does a non-torsion element have a positive height gap?

Let $d$ be the field degree and write $h$ for the absolute logarithmic
height of the tuple $(1,\gamma)$. If $\gamma\ne 0$ is not a root of unity,
the source proves
```text
1 ≤ 2 d T h,       T = d (2 · 6^d + 1)^(d+1) + 1.
```

This is the non-torsion input to the
[exponent bound](../../SkolemZero/ExponentialZeroHeightBound.md).
The [source is project-03 P.M09757](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M09757.lean), especially
[its final case split at lines 129–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M09757.lean#L129-L202).

1. If a finite place has $|\gamma|_v>1$, its value is at least $2$.
   The relative height is at least this local value, so $dh\ge\log 2$
   and the displayed inequality follows.
2. Otherwise $\gamma$ and all its powers are integral. A height below
   the proposed gap would force every conjugate of each of the first
   $T$ positive powers to have norm at most $e<3$. These powers are
   distinct: a repetition would let us cancel the smaller power and
   produce a positive power equal to one.
3. An integral element with conjugate norms at most $3$ has
   minimal-polynomial degree at most $d$ and integer coefficients of
   absolute value at most $6^d$ (the conjugate and binomial factors
   contribute $3^d$ and $2^d$). There are at most
   $(2\cdot 6^d+1)^{d+1}$ such polynomials, with at most $d$ roots
   each. The finite root pool thus has at most $T-1$ elements,
   contradicting the $T$ distinct powers.

[BoundedPolynomialPool.lean](BoundedPolynomialPool.lean) isolates the
finite count. In [Proof.lean](Proof.lean),
`heightGapOfLocalDomination` states explicitly which height comparisons
the argument uses. The final theorem derives those comparisons from the
[local height and integrality facts](../CubicDiscriminantBound/README.md)
and gives the original unconditional height-gap input.

| Archive declaration and lines | Teaching declaration |
| --- | --- |
| `w015312`, 12; `w331184`, 14 | `distinctPowerThreshold`, `nonTorsionHeightGapDenominator` |
| `w182298`, 18–30 | earlier `integralOfFinitePlacesLeOne` |
| `w136906`, 32–35; `w776794`, 37–51 | `finitePlaceLePaddedRelativeHeight` |
| `w970388`, 53–55, and 57–79 | `boundedIntegerPolynomials` and its count, degree and membership lemmas |
| `w117262`, 81–83; `w589204`, 85–93 | `boundedPolynomialRoots`, `cardBoundedPolynomialRootsLe` |
| `w960013`, 95–121 | `memBoundedRootsOfIntegralSmallConjugates` |
| `w004994`, 123–127 | `powerDifferenceIsOneOfEqualPowers` |
| `w011300`, 129–202 | `heightGapOfNotRootOfUnity` |

## Replay

From the repository root with its pinned Lean toolchain and Mathlib
artifacts and the local cubic-discriminant height modules available:

```sh
lake env python3 scripts/check_examples.py Notes/NontorsionHeightGap --plan
lake env python3 scripts/check_examples.py Notes/NontorsionHeightGap
```

The [checker](Check.lean) imports the actual reading-edition theorem
and compares the two constants' types and values and the full theorem
type. It audits both proofs' axioms, rejects using the old height-gap
proof, and checks that the new dependency path uses the bounded root
pool and the local height facts. It does not import the subspace proof
or the Skolem computation.
