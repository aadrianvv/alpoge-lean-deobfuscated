# Why a matrix algebra has a short-word coordinate formula

For each $k$ let $V_k$ be the span of words of length at most $k$.
Prepending a generator sends $V_k$ into $V_{k+1}$. If one step stops
growing, the next also stops: remove the first letter of a longer word,
use the previous equality on its tail, then prepend that letter.
If all steps were strict through the ambient dimension, the dimensions
would exceed that ambient dimension. So the span has stabilized by
$k=\dim_K R$. It contains the identity, and left multiplication by
every generator preserves it. Algebra induction then gives the
short-word spanning assertion.

For $n\times n$ matrices, choose a basis of such words of length at most
$n^2$. The columns of the integer matrix $M$ are the flattened
integral words, before changing scalars to the characteristic-zero
field $K$. With $G=M^\mathsf{T}M$, put
$q=\det G$ and $C=\operatorname{adj}(G)M^\mathsf{T}$. The decisive
identity is
$$
  CM=\operatorname{adj}(G)M^\mathsf{T}M=qI.
$$
To see that $q\ne0$, use the norm-square argument **over the integers**:
$Gv=0$ forces $Mv=0$, since $v^\mathsf{T}Gv$ is a sum of squares.
The columns are independent after mapping into $K$, and characteristic
zero then forces the integral vector $v$ to be zero. No ordering of $K$
is required. The identity gives the coordinate formula on the basis
words and then on their span. To bound $q$, first bound an entry of a
word of length $k$ by $(nH+1)^k$; apply the resulting bound to the entries
of $G$ and then to its determinant. The original slack formula is used
unchanged.

## Source and replay

Adapted from Alpöge, Anonymous and Claude's
[project-zilber-pink P.M47473:9–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M47473.lean#L9-L86).
The [Reading Edition](../../Edition/P/SpecialPoints/M/MatrixWordSpanningWithDenominators.lean)
has the matching spans 14–24, 25–46, and 47–91; it owns the unchanged
numeric bound `slack` from original line 8.

The coordinate formula is used over $\mathbb Q$ at
[P.M00396:44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M00396.lean#L44)
and over $\mathbb Q_p$ at
[P.M61588:18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M61588.lean#L18).
The entry bound is used separately in
[P.M45602:20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M45602.lean#L20).
This chapter does not prove either downstream height or norm estimate.

[Check.lean](Check.lean) checks all three full types by kernel
reflexivity, the exact declaration owners and binders, actual proof use,
and independence from the original proofs.

~~~sh
lake env python3 scripts/check_examples.py Notes/ShortMatrixWords
~~~
