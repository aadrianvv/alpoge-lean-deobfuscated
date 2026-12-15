# Why does an adjoined-root norm commute with specialization?

Let `G` be monic over a commutative ring `R`, and write `a` for the
class of `X` in `R[X]/(G)`. The algebra norm of `H(a)` is the
determinant of the linear map that multiplies by `H(a)`. In the power
basis `1, a, …`, column `j` is the coordinate vector of `H(a)aʲ`.
To get that column, multiply `H` by `Xʲ` and take the remainder modulo
`G`.

[NormSpecialization.lean](NormSpecialization.lean) separates the
column calculation from the change of coefficients. Applying
`f : R →+* S` to a remainder modulo a monic polynomial gives the
remainder after applying `f`. If `S` is nontrivial, the mapped
polynomial is still monic of the same degree, so the two power bases
have matching index sets. The matrices agree after reindexing, and
taking the determinant commutes with `f`. If `S` is trivial, the two
norm values are equal automatically. Neither injectivity nor
separability is needed.

## A specialization that loses information

Over the integers, take `G = X² − 2` and `H = 1 + X`. Multiplication
by `1 + a` sends `1` to `1 + a`, and sends `a` to `2 + a`. Its
matrix in the basis `(1,a)` is

$$
\begin{pmatrix}1&2\\1&1\end{pmatrix},
$$

with norm `−1`. Reduction modulo 2 identifies 2 and 0, and the
defining polynomial becomes `X²`, with a repeated root. The specialized
norm is still the reduction of the original norm: `1` in `ℤ/2ℤ`.
The [check](Check.lean) verifies the two matrix columns, the integer
norm, noninjectivity, and the specialized norm.

## Sources and replay

[Project-02 P.M33800:6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M33800.lean#L6-L15)
is the matrix entry computation `w513291`;
[lines 17–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M33800.lean#L17-L32)
are the norm calculation `w662468`.
[Project-02 P.M26157](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-02/src/P/M26157.lean)
uses this norm identity for coefficient specialization of a resultant;
that later result is not part of this example.

[Check.lean](Check.lean) compares both full types with
[Edition:11–37](../../Edition/P/Arithmetic/A/AdjoinRootNormBaseChange.lean#L11-L37),
checks the key remainder and determinant dependencies, and rejects
delegation to the Edition proof. The teaching proof itself imports
only Mathlib. With the pinned Lean and Mathlib available, run from
the repository root:

~~~sh
python3 scripts/check_examples.py Notes/AdjoinedRootNorm --plan
lake env python3 scripts/check_examples.py Notes/AdjoinedRootNorm --record
python3 scripts/check.py
~~~

The second command records a replay fingerprint only after the actual
checks pass. The plan does not run Lean or create a record.
