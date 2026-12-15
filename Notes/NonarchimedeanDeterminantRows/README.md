# When does the nonarchimedean determinant row bound become exact?

For a matrix $G$ over a field with a real-valued nonarchimedean valuation
$b$, form the product of its row maxima:
`∏ i, sup_j b (G i j)`. This chapter checks two original statements. That
product bounds $b(\det G)$ from above, and one determinant-one change of
rows achieves a product at most $b(\det G)$. The transformed determinant
is still $\det G$, so the bound is attained.

- **One choice per row.** Expand the determinant into permutation terms.
  Each term takes one entry per row. The sign has valuation one and the
  valuation of a sum is at most the largest valuation of its summands.
- **Singular case.** Find a nonzero row vector $w$ with $wG=0$, and choose an
  index $k$ where $w_k\ne0$. Replace row $k$ of the identity by $w/w_k$.
  The determinant is one: the coefficient of the original row $k$ in
  the new row is one. The new row $k$ of the transformed matrix vanishes.
- **Invertible case.** Take a diagonal matrix $D$ with one diagonal entry
  $\det G$ and all the others one. Then $H=DG^{-1}$ has determinant one
  and $HG=D$. The row-maximum product of $D$ is $b(\det G)$. In dimension
  zero, use the identity: the empty determinant and product are both one.

For example, if both rows of a two-by-two matrix are the same, use
$w=(1,-1)$. The determinant-one row change replaces the first row by the
difference of the rows, so its contribution to the product is zero.

## Source and replay

These are adapted from the original Alpöge–Anonymous–Claude proof in project-02
[`P.M86581`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M86581.lean).
The new proof of the singular normalization uses determinant linearity in
the replaced row of the identity, rather than reducing to Cramer's rule.

| Original project-02 statement | Reading Edition | Teaching declaration |
| --- | --- | --- |
| [P.M86581:13–21, `w080698`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M86581.lean#L13-L21) | [19–27, `valuation_det_le_prod_rowMax`](../../Edition/P/Arithmetic/L/LatticeVolumeDeterminant.lean#L19-L27) | `valuationDetLeProductOfRowMaxima` |
| [P.M86581:39–78, `w460964`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M86581.lean#L39-L78) | [45–84, `exists_sl_reduction_le_det`](../../Edition/P/Arithmetic/L/LatticeVolumeDeterminant.lean#L45-L84) | `existsDetOneRowChangeLeValuationDet` |

The source applies both inequalities to the determinant norm of a
transformed orthonormal frame at P.M86581:83–89. This example does not
translate that volume statement.

The replay compares both full matrix theorem types, checks standard
axioms and the row-bound and normalization steps, and verifies that the
teaching proofs do not depend on the imported original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/NonarchimedeanDeterminantRows
```
