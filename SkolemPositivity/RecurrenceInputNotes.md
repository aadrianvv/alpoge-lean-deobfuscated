# Recurrence input conventions and edge cases

## Forward coefficients vs. reversed coefficients

Positivity takes the coefficients in forward order:
$u_{m+k}=\sum_{i=0}^{k-1}a_i u_{m+i}$. The state starts with
$[u_0,\dots,u_{k-1}]$, then drops its head and appends the dot product
with $a$. See the [recurrence equation and characteristic polynomial](../Edition/Statements/SkolemPositivity.lean#L16-L20)
and the [list update](../Edition/Statements/SkolemPositivity.lean#L49-L55).

The companion zero-detection statement uses `Fin.rev i` in
[`recStep` and `recSeqList`](../Edition/Statements/SkolemProblem.lean#L20-L31).
For equal-length input lists, reverse the **coefficients** but keep the
initial terms in the same order to get the same sequence. For example,
$u_{m+2}=-2u_m+3u_{m+1}$ takes `[-2, 3]` for positivity and
`[3, -2]` for zero detection.

## Order zero

For `a = []`, equal lengths force `init = []`. The polynomial is
$X^0-0=1$, whose constant coefficient is nonzero and which is separable
([`Polynomial.separable_one`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/FieldTheory/Separable.lean#L60-L62)). Thus both
[`IsRecList`](../Edition/Statements/SkolemPositivity.lean#L75-L76) and
[`IsSimpleList`](../Edition/Statements/SkolemPositivity.lean#L53-L55)
allow the empty pair. At time zero the head defaults to zero. At every
later time the state is `[0]`. The
[empty-input lemma](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L246-L254)
proves that every term is zero (project-03, P.M34347, lines 241–249).
Both nonnegativity tests are therefore specified to accept.

## A zero at the front of the forward coefficient list

For $k>0$, the characteristic polynomial is monic with constant
coefficient $-a_0$. An initial **coefficient** $a_0=0$ therefore falls
outside the positivity input promise. A zero in the initial **terms**
is allowed, as is a vanishing $a_{k-1}$ if the other input conditions
hold.

If $a_0=0$, the shifted sequence $v_m=u_{m+1}$ satisfies the shorter
recurrence with coefficient list `a.tail` and initial list `init.tail`.
This drops the **last** coefficient in the reversed convention; see
[`rec_seq_succ_of_last_coeff_zero`](../Edition/P/Roth/R/RecurrenceLastCoefficientZero.lean#L40-L54)
(project-03, P.M49425, lines 34–48). Ultimate nonnegativity is unchanged
by the shift. For global nonnegativity, also check the original $u_0$.
Repeat the reduction if the shorter coefficient list still starts with zero.
