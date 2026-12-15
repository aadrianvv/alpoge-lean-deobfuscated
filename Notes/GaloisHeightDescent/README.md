# Height bounds for a span descended to the base field

Let $L/F$ be a Galois extension of number fields, and let a finite family of
rows $v_a \in L^\beta$ be stable under the Galois action. Assume every row has
logarithmic height at most $h$. The original theorem produces $s \leq |\beta|$
rows over $F$ whose images span the same $L$-space. Each output coordinate
$w_{ib}$ satisfies
```text
[L:F] * logHeight₁(w_{ib}) ≤ s*h + s²*[L:ℚ].
```
This is a spanning-family statement with an explicit coordinate-height bound.
It also allows the zero span; its coordinate assertion is then vacuous.

## Why normalization descends

Choose $s$ independent rows and an invertible $s$-by-$s$ submatrix $N$ of pivot
columns. Write $A$ for all columns of the chosen rows. Cramer's rule gives
$W=N^{-1}A$. A row $u$ in the span can be reconstructed by multiplying its
pivot coordinates against the rows of $W$. The equation $NW=A$ proves this for
each generator, and linearity gives it for the whole span.

For a Galois automorphism $\sigma$, conjugating the equation gives
$\sigma(N)\sigma(W)=\sigma(A)$. The conjugated generators also lie in the same
span, so the pivot reconstruction rule gives $\sigma(N)W=\sigma(A)$.
Cancel the invertible $\sigma(N)$ to see that $W$ is fixed. The Galois fixed
field gives the entries of $W$ over $F$. This avoids a separate matrix of
change-of-basis coefficients for every automorphism.

Cramer's rule writes each entry as a quotient of two minors, with one pivot
column changed. Expand the two determinants into signed products of row
entries. The signs cost no height, the row products cost at most $s h$, and
the number of summands costs at most $s^2[L:\mathbf Q]$. Finally the genuine
[tuple field-extension formula](../NumberFieldHeightExtension/README.md)
applied to the pair $(x,1)$ accounts for the factor $[L:F]$ on the descended
coordinate, not on the bound for the input rows.

## Source and replay

This is a reading of the Alpöge–Anonymous–Claude proof in project 02
[`P.M56825`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M56825.lean).
The project 05 copy is byte-identical.
[Reading edition](../../Edition/P/Consequences/G/GaloisDescentHeightBound.lean):

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `logHeightZeroOfCubeFixed` | 16–22, `w218459` | 22–28 |
| `pairOfMinorHeights` | 24–61, `w886522` | 30–67 |
| `logTwiceFactorialLeSquare` | 63–76, `w745875` | 69–82 |
| `scalarLogHeightScales` | 78–83, `w995114` | 84–89 |
| `existsNonzeroPivotMinor` | 85–107, `w616471` | 91–113 |
| `existsBaseFieldSpanningFamilyOfBoundedHeight` | 109–228, `w869896` | 115–234 |

`reconstructRowFromPivots` and `spanOfLeftMatrixProductLe` are private
reorganizations of the original proof, not additional exported claims.
`Check.lean` checks the six original types, axioms and actual proof dependencies.
The teaching proof uses the checked extension formula rather than either original
proof module. It does not re-prove the nearby normalized scalar invariance
theorems in `P.M68954` or `P.M50812`.

```sh
lake env python3 scripts/check_examples.py Notes/GaloisHeightDescent
```
