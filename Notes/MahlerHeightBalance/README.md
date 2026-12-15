# From the maximal root height to the conditional Mahler bound

This topic uses the [readable integer Mahler discriminant bound](../MahlerDiscriminant/IntegerLogBound.md)
from `Notes.MahlerDiscriminant.IntegerLogBound`. It does not replace or
edit that earlier chapter.

Alpöge, Anonymous, and Claude’s project-05 [P.M92478:75–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L75-L202) proves the
conditional implication named
`MahlerBoundFromRootHeights`. In the archive's notation,
[its exact type](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M89310.lean#L60) is
`w338904 : Prop := ∀ G G', Lift G G' → w751052 G → w677964 G'`.
The height estimate `w751052` is an input. Given
`Lift G G'` as well, the result bounds the Mahler measure of the
primitive integer polynomials in `w677964`. In particular, it
does not assert that every polynomial of bounded degree has bounded
Mahler measure, or prove a square-run theorem unconditionally.

## How the proof finds the inputs of the final calculation

1. **Budget the window and the final bound.** With
   $K=(r+1)r^2$, put $J=6rK+6$ and
   $N=K(r!+r^2+G(J+r))$. The actual iterate bounds give
   $J\le G^{[7]}(r)$, $N\le G^{[11]}(r)$, and
   $3^N\le G^{[12]}(r)$. The lift dominates the 99th iterate.
   Thus the original value hypotheses apply throughout $i<J$ and the
   original target covers $3^N$. This also gives $G'(r)\ge1$.
2. **Choose a root only when one exists.** The retained Mahler estimate
   controls $\log M(f)$ by a sum over the root multiset. If the multiset
   is empty, the sum is zero, so $M(f)\le1$. Otherwise choose a root
   $\beta$ of largest normalized height. Mapping $f$ to $\mathbb Q[X]$
   gives one nonzero polynomial that both proves the root is integral
   over $\mathbb Q$ and witnesses that its minimal polynomial has degree
   at most $\deg f$. Apply this bound to every root. There are at most
   $r$ root occurrences (with multiplicity), and each weighted height is
   at most $r$ times the largest height. Including the retained coefficient
   $\deg f+1$ gives the required bound
   $\log M(f)\le(r+1)r^2\,h(\beta)$.
3. **Use an integral generator of the same root field.** Let $x$ be
   the simple generator in $\mathbb Q(\beta)$. Multiplying $x$ by
   $a=\mathrm{lc}(f)\ne0$ gives an algebraic integer. The generated
   intermediate field also contains $x$: it contains $a^{-1}$ and $ax$.
   Every conjugate of $x$ is another root of $f$. Factoring that root
   out of $f$ shows $|a|\,|\varphi(x)|\le M(f)$ for each embedding
   $\varphi$, which is the input of the retained field-discriminant
   estimate. This step does not identify the field discriminant with
   the polynomial discriminant.
4. **Apply the earlier cut.** Use the root-height hypothesis at index
   $J+r$, with exceptional integer $c\,\mathrm{lc}(f)\operatorname{disc}(f)$.
   The preceding ingredients now supply all four inputs to
   [the final absorption calculation](Absorption.md).

## Source and verification

| Archive project 05 | Edition | Teaching |
| --- | --- | --- |
| [P.M92478:18–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L18-L24), `w021136` | [23–29](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L23-L29) | `complexRootHeightNonneg` |
| [P.M92478:26–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L26-L31), `w309570` | [31–36](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L31-L36) | `leadingNormMulRootLeMahler` |
| [P.M92478:51–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L51-L73), `w902679` | [56–78](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L56-L78) | `mahlerBudgetFitsGrowthLift` |
| [P.M92478:75–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L75-L202), `w566174` | [80–207](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L80-L207), `derive_mahler_bound_of_balance` | `deriveMahlerBoundFromRootHeights` |
| [P.M89310:45–50, 54–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M89310.lean#L45-L60) | [50–55, 59–65](../../Edition/P/Consequences/P/PowerfulValuesAndPolynomialRigidity.lean#L50-L65) | The original root-height, Mahler-bound, and implication definitions are retained. |

The retained imports are P.M99728 (Mahler measure from weighted root
heights), P.M31153 (field discriminant from a bounded integral generator),
and P.M35996 (growth iteration). P.M99728 also uses P.M90300's
archimedean height estimate. The stock checker compares the public endpoint and four private theorem types
with their Edition originals and audits proof dependencies. It checks the proof terms from the endpoint
through the local cut to the readable P.M74247 logarithmic theorem, and
from there to the readable complex inequality and discriminant transport.
The teaching dependency closure may use neither original proof module,
P.M92478 nor P.M74247.

The next call is [P.M82039:105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M82039.lean#L105) (Edition
[112](../../Edition/P/Consequences/C/ComputableDerivedBoundCorollaries.lean#L112)).
That higher-level assembly is out of scope.

## Replay

[Proof.lean](Proof.lean) contains the scalar comparison and the
[extracted closing calculation](Absorption.md).
[Endpoint.lean](Endpoint.lean) supplies the chosen root and original
growth budget. [Check.lean](Check.lean) uses the source comparisons
and the actual proof dependencies. The optional temporary comparison of the
extracted tail is described in [Absorption.md](Absorption.md).

```sh
python3 scripts/check_examples.py Notes/MahlerHeightBalance --plan
lake env python3 scripts/check_examples.py Notes/MahlerHeightBalance --record
python3 scripts/check.py
```
