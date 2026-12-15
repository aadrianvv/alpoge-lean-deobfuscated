# Why eliminating one variable squares the homogeneous degree

Let $f$ and $g$ be homogeneous forms of degree $m$. Split off their first
variable $T$ and form the Sylvester determinant with the two degree slots
both set to $m$. The resulting polynomial in the remaining variables is
homogeneous of degree $m^2$. No monicity or nonvanishing is assumed: the
zero polynomial is homogeneous in every degree, and the degree slots
need not be the actual degrees in $T$.

1. **Find the weight of an entry.** The coefficient of $T^k$ is a form
   of degree $m-k$ in the other variables. A column shifted by $j$ has
   its $k$th coefficient at row $r=j+k$. Its degree is therefore
   $(m+j)-r$. Rows outside the coefficient block are zero. The same
   calculation works in both blocks, for $g$ on the left and $f$ on the right.
2. **Follow one determinant term.** A nonzero term selects one entry
   per column and uses every row exactly once. Its degree is the sum
   of the column weights minus the sum of the row weights, regardless
   of the permutation. Zero terms cause no exception, and a permutation
   sign is a scalar of degree zero.
3. **Pair the two blocks.** The two columns with offset $j$ each have
   weight $m+j$, while rows $j$ and $m+j$ together have weight $j+(m+j)$.
   Thus the column pair contributes $m$ more than the row pair. There
   are $m$ pairs. For $m=2$, the column weights are $2,3,2,3$ and the
   row weights are $0,1,2,3$: $10-6=4$.

The original proof is by Alpöge, Anonymous, and Claude.
[Project 05, P.M49760](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M49760.lean)
and the project 09 copy are byte-identical.
The [reading edition](../../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean)
uses the same determinant and the specification from `P.M39432`.
At [`P.M90539:44`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M90539.lean#L40-L45),
this supplies the degree-$m^2$ input to the induction for homogeneous
ideal membership. The induction, ideal membership of the resultant,
and common-root lifting are not part of this example.

## Source and replay

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `determinantHomogeneousFromWeightBalance` | 16–38, `w418678` | 21–43 |
| `homogeneousCoefficientAfterEliminating` | 40–42, `w837131` | 45–47 |
| `sylvesterColumnWeight` | 44–45, `w240890` | 49–50 |
| `sylvesterWeightBalance` | 47–50, `w657410` | 52–55 |
| `sylvesterEntryDegree` | 52–75, `w608427` | 57–80 |
| `resultantHomogeneousOfEqualDegree` | 80–82, `w118145` | 85–87 |

The checker compares all six types and the column-weight definition,
checks standard axioms and the named proof steps, and rules out dependence
on the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/SylvesterResultantHomogeneity
```
