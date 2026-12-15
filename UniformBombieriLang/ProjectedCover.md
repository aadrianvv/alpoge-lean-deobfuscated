# Transporting a given cover to extension points

Take `Ω ⊆ K ⊆ k` with `rank_Ω K ≤ σ`. The
[padded decoder](LinearBasisDescent.md) lifts every `K`-valued
point to an `Ω`-valued tuple in `Nσ` coordinates. Pulling back the
degree-`σ` equations of `X` gives equations of degree at most
`σ` for the inverse image. The proof applies the given base-field
cover to that inverse image.

Next send each piece forward and take the closure defined by its
polynomial equations. The family has no more pieces than before.
Each extension point is covered because its lift is in an old
piece. The [projection theorem](ProjectionDominance.md) makes
the new pieces irreducible and would pull any dominance witness
back to the old piece, where such a witness is excluded.

The three additional inputs remain explicit:

- A cover of the base-field points of each indicated inverse image.
- A bound `d` for the degrees of the equations of the **forward**
  image closures. Linear pullback gives no such forward bound.
- General-type transfer along the specified field embeddings.

The conclusion is a bounded cover of the extension-field points.
It is not a proof of those inputs, does not use the separate
[product separator](CoveredSetSeparator.md) theorem, and does not
give a point-count bound.

[Project-04 P.M93769, lines 111–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M93769.lean#L111-L120)
is the exact source of the assembly. [CheckProjectedCover.lean](CheckProjectedCover.lean)
compares its complete conditional type to
[`push` in Edition](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L117-L126),
checks its axioms, and rejects delegation to the old projection or
generic-point proof module.

## Narrow replay

With the generic tuple, the pullback/projection/cover definitions
and the basis decoder companions present, install the repository's
pinned Lean 4.34.1 and restore the Mathlib cache. Then run:

```sh
python3 scripts/check_examples.py UniformBombieriLang --plan
lake env python3 scripts/check_examples.py UniformBombieriLang
```

The example runner builds the original target once, compiles the teaching
proofs in dependency order, and runs the exact comparisons.
