# Bound the discriminant without dividing by each root's weight

Let f be a positive-degree complex polynomial, with degree \(d=k+1\)
and leading coefficient a. The original bound is
\[
  |\operatorname{disc}(f)|\le 2^{d(d-1)} M(f)^{2(d-1)},
\]
where \(M(f)\) is its Mahler measure. Repeated roots are allowed; the root
multiset is not replaced by a set.

Write \(m_\alpha=\max(1,|\alpha|)\) and
\(W=\prod_\alpha m_\alpha\), with the product over root occurrences. For each occurrence of \(\alpha\),
let \(D_\alpha\) be the product of \(|\alpha-\beta|\) over all remaining
occurrences after erasing that one. The resultant with the derivative gives
\[
  |\operatorname{disc}(f)|=|a|^{2k}\prod_\alpha D_\alpha,
  \qquad M(f)=|a|W.
\]
Use the triangle inequality and \(m_\alpha,m_\beta\ge1\) to get
\[
  |\alpha-\beta|\le m_\alpha+m_\beta\le2m_\alpha m_\beta.
\]
There are \(k\) factors in \(D_\alpha\). Multiplying its bound by
\(m_\alpha\) restores the missing weight, so
\(m_\alpha D_\alpha\le2^k m_\alpha^k W\).
Multiplying over all \(d\) occurrences gives
\[
  W\prod_\alpha D_\alpha\le2^{dk}W^{k+d}
     =2^{dk}W^{2k+1}.
\]
Now cancel \(W>0\) just once. Unlike the original proof, no per-root
division by \(m_\alpha\) or product of quotients is needed. This also
covers \(d=1\) with an empty product after erasure.

## Source and replay

Archive project 05,
[P.M74247](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M74247.lean#L11-L87).

| Archive lines | Edition declaration in `ArithmeticResults.PolynomialGrowth3` | Teaching declaration |
| --- | --- | --- |
| 11–13, private `w825482` | [`norm_multiset_map_prod`](../../Edition/P/Consequences/D/DiscriminantBoundFromMahlerMeasure.lean#L16-L18) | `normOfMappedProduct` |
| 15–21, private `w133483` | [`norm_sub_le_two_mul_max`](../../Edition/P/Consequences/D/DiscriminantBoundFromMahlerMeasure.lean#L20-L26) | `rootDistanceLeWeightedProduct` |
| 23–87, private `w035628` | [`norm_discr_le_mahlerMeasure_pow`](../../Edition/P/Consequences/D/DiscriminantBoundFromMahlerMeasure.lean#L28-L92) | `normDiscriminantLeMahlerPower` |

The complex estimate is used at
[P.M74247:119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M74247.lean#L119).
The [next chapter](IntegerLogBound.md) takes up the integer transport and
logarithmic bound. Subsequent square-run results are outside this example.

[Proof.lean](Proof.lean) imports only Mathlib. [Check.lean](Check.lean)
compares all three original types and binder modes, checks standard
axioms, and rejects proof dependence on the original proof module.

```sh
python3 scripts/check_examples.py Notes/MahlerDiscriminant --plan
lake env python3 scripts/check_examples.py Notes/MahlerDiscriminant --record
python3 scripts/check.py
```
