# Computing the period and the two Skolem cutoffs

The published zero computation uses three numerical outputs: the residue
period `skolemResiduePeriod N`, the whole-sequence cutoff
`zeroPeriodicityCutoff A C N M`, and the inclusive search cutoff
`zeroSearchCutoff A C N M`. The two arithmetic functions $A$ and $C$
are supplied as computable functions. This proof computes the cutoffs
from them; it does not prove that the arithmetic estimates are valid or
that the zero predicate is ultimately periodic.

A bounded sum is a recursion on its length: start at zero and add the
next entry. Run this recursion twice to obtain a rectangular sum. At
order $N$ both arithmetic envelopes use rows $0,\ldots,N$ and
columns $0,\ldots,N!$. The entries differ: $A(i,N,d)$ and $C(i,d)$.
They do not require a monotonicity property of either function.

Write $L(q)$ for the residue period of order $q$ and $T(q,M)$ for
the class-index bound `levelBound A C q M`. The whole-sequence
periodicity cutoff is
$
  N + \sum_{q=0}^N L(q)\bigl(T(q,M)+1\bigr).
$
The contribution uses the **summation order** $q$, not the requested
order $N$. The search cutoff adds $L(N)$. Whether these numbers
suffice for a particular recurrence is proved separately in the
[bounded decision route](../../SkolemZero/ReadableBoundedDecisionRoute.md).

## Source and replay

[Project-03 P.M99389](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L11-L143) supplies the exact
computability result, with the definitions of the cutoffs unchanged
from [P.M40951:26–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L26-L49). The [reversible
comparator](../../Edition/P/Roth/S/SkolemPeriodAndBoundComputability.lean)
is imported only by [Check.lean](Check.lean).

| Archive passage | Reading step |
| --- | --- |
| [P.M99389:43–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L43-L54), `w540486` | `computableSumOverRange` |
| [P.M99389:60–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L60-L83), `w038771`, `w352400` | `computeResiduePeriod`, `computeCoefficientRadius` |
| [P.M99389:85–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L85-L119), `w316424`, `w111084`, `w479594` | The shared rectangular fold, two envelopes, and class-index cutoff |
| [P.M99389:121–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L121-L143), `w982845`, `w297355`, `w969478` | Sum over possible orders, add one period, and return all three outputs |

The check compares nine full types and their binder modes, checks the
standard axioms, and requires the actual shared fold and output stages
in the adapted proof. It rejects dependencies on the original proof.

```sh
python3 scripts/check_examples.py Notes/SkolemCutoffComputability --plan
lake env python3 scripts/check_examples.py Notes/SkolemCutoffComputability
```
