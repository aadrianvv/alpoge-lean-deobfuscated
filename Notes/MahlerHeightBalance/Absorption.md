# Absorb the logarithmic Mahler term

This page follows the [integer discriminant bound](../MahlerDiscriminant/IntegerLogBound.md) into
the nonempty-root branch of project 05's [P.M92478](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L165-L202).
It translates the last calculation, not the whole conditional square-run
argument.

Use the notation of the source: $r$ bounds the polynomial degree $n$,
$x$ is the previously selected generator of the root field of degree $d$,
$H$ is its normalized height, and $L=\log M(f)$ for the complex image of
the integer polynomial $f$. Thus $1\le d\le n\le r$ and $H,L\ge0$.
Put $K=(r+1)r^2$. The prior root-height estimate is $L\le KH$.

The height inequality contains
$\log|c\,\mathrm{lc}(f)\operatorname{disc}(f)|$ and the logarithmic **field**
discriminant divided by $d$. Splitting the first term uses nonzero
$c$, leading coefficient and polynomial discriminant. Divisibility
$c\mid r!$ bounds its multiplier term by $\log(r!)$, and the leading
coefficient contributes at most $L$. The two distinct discriminant bounds
contribute
\[
  n(n-1)\log 2+(2n-2)L,\qquad
  (d-1)(\log 2+L),
\]
respectively. The first is the actual call to the preceding chapter;
the second is the source's earlier generator estimate, divided by $d>0$.

After adding these, the coefficient of $\log 2$ is at most $r^2$,
and the coefficient of $L$ is $2n+d-2\le3r$. If $A=\log(r!)$ and
$C=G(J+r)$, the resulting inequality gives
\[
  (e-3rK)H \le A+r^2\log 2+C,\qquad e=J/2-2.
\]
The translated scalar proof explicitly isolates $e-3rK$ before multiplying
by the nonnegative height. The source chooses $J=6rK+6$, so $e=3rK+1$
and the left-hand side is at least $H$. This is the reason for the
sample length: the feedback through $L\le KH$ can be absorbed without
losing the final copy of $H$.

Finally set $N=K(r!+r^2+G(J+r))$. The estimates $\log(r!)\le r!$ and
$\log 2\le1$ give $L\le N$. Exponentiation gives $M(f)\le3^N$, and the
source's existing growth estimate $3^N\le G'(r)$ closes this branch.

| Project 05 archive | Edition | Teaching |
| --- | --- | --- |
| [P.M92478:33–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L33-L49), private helper `w513871` | [38–54](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L38-L54), `absorb_height_balance_terms` | `absorbMahlerHeightFeedback` |
| [P.M92478:165–202](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L165-L202), final local branch of `w566174` | [170–207](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L170-L207), tail of `derive_mahler_bound_of_balance` | `finishMahlerHeightBalance`, extracted local argument |
| [P.M92478:176](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M92478.lean#L176), call to `w603515` from P.M74247 | [181](../../Edition/P/Consequences/M/MahlerMeasureFromHeightBalance.lean#L181), `log_discr_le_mahler_bound` | `integerLogDiscriminantLeMahler` |

The extracted type keeps the source's root field $\mathbb Q(\beta)$,
the generator $x$, the exact $J$ and $N$, the nonzero and factorial
conditions, and the same $G'(r)$ conclusion. It takes the previously
proved field-discriminant bound, height balance, root-height control of
$L$, and growth inequality as inputs. It does not translate root
selection, exponent-growth closure, or the empty-root branch.

[Check.lean](Check.lean) contains the literal
archive blocks between its source markers. The shell around the tail
reconstructs the local inputs of the source. It compares the scalar type
structurally and the extracted type by definitional equality (the
archive writes the normalized height as `StatementData.ht x`).
It checks the two proofs actually use their respective scalar and
logarithmic bounds, accepts only the standard axioms, and rejects
teaching proof dependencies on either original proof module
or the archived blocks. No new mathematical theorem is claimed.
