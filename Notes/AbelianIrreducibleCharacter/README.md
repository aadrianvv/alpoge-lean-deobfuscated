# Why a commutative irreducible representation has a linear character

Let a commutative group act irreducibly on a finite-dimensional complex vector
space $W$. Every group element acts by a scalar and the space is
one-dimensional. For the finite group in the archived character statement,
the trace character is therefore the value of a monoid homomorphism
$H\to\mathbb C^\times$.

1. **Find an invariant eigenspace.** Fix an action map $\tau(a)$ and choose an
   eigenvalue over $\mathbb C$. Every $\tau(h)$ commutes with $\tau(a)$, so
   it sends the chosen eigenspace to itself. This space is nonzero, and hence
   it is all of $W$ by irreducibility.
2. **Find an invariant line.** The line spanned by any nonzero vector is
   invariant under scalar multiplication. Irreducibility makes it all of
   $W$, so the dimension is one.
3. **Compare scalars inside `End(W)`.** The map sending a scalar to its
   scalar endomorphism is an injective ring homomorphism because $W$ is
   nonzero. Compare the identity and multiplication laws after this map:
   the action is multiplicative, so the scalar coefficients are too. A
   monoid homomorphism from a group takes values in units. Finally the
   trace of a scalar action in dimension one is that scalar.

The source is the Alpöge–Anonymous–Claude proof in project-zeros
[`P.M31136`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M31136.lean).
The definition of irreducibility is retained from `P.M55825`. The character
theorem supplies the commutative branch of the quasi-elementary monomial
argument: `P.M91716:67–69` replaces the trace character by the linear
character and applies the whole-group induction case. This example does
not translate the subsequent noncommutative branch.

## Source and replay

[Reading edition](../../Edition/P/Zeta/A/AbelianIrreducibleOneDimensional.lean):

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `actionIsScalar` | 17–35, `w840684` | 22–40 |
| `dimensionOneOfScalarAction` | 37–53, `v779947` | 42–58 |
| `irreducibleCharacterIsLinear` | 57–80, `w463413` | 62–85 |

The replay compares all three original types, checks the standard axioms and
the named proof steps, and checks that none of the rewritten proofs uses the
original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/AbelianIrreducibleCharacter
```
