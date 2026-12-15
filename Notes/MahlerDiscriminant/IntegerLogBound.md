# From the complex bound to a logarithmic integer bound

Let g be an integer polynomial of degree \(d\ge1\), let F be its image over
ℂ, and write \(D=|\operatorname{disc}(g)|\) and \(M=M(F)\). The conclusion
is the original inequality
\[
  \log D\le d(d-1)\log 2+(2d-2)\log M.
\]
There is no monicity or nonzero-discriminant hypothesis.

The resultant computed from g and its derivative maps to the resultant
computed from F and its derivative. Both are their respective
discriminants times the same sign and leading coefficient. That factor
is nonzero, even when the discriminant is zero, so cancelling it
identifies the image of the integer discriminant with the complex one.

Use [the complex Mahler bound](README.md) to bound \(D\) by
\(U=2^{d(d-1)}M^{2(d-1)}\). Since g is a nonzero integer polynomial,
\(M\ge1\) and hence \(U\ge1\). So \(\max(1,D)\le U\). Now
\(\log D\le\log^+D=\log\max(1,D)\le\log U\). This handles the
zero-discriminant case without a separate inequality, using Lean's
totalized convention \(\log 0=0\). Splitting the logarithm of the product
and powers gives the exact stated exponents.

## Source and replay

Archive project 05,
[P.M74247](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M74247.lean#L89-L128).
Line 119 is the actual invocation of the preceding complex bound. The
public statement alias
[`w827589`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M95185.lean#L48-L51)
is written out and not altered.

| Archive lines | Edition declaration in `ArithmeticResults.PolynomialGrowth3` | Teaching declaration |
| --- | --- | --- |
| 89–103, private `w240948` | [`discr_map_intCast_complex`](../../Edition/P/Consequences/D/DiscriminantBoundFromMahlerMeasure.lean#L94-L108) | `discriminantIntCastToComplex` |
| 105–128, `w603515` | [`log_discr_le_mahler_bound`](../../Edition/P/Consequences/D/DiscriminantBoundFromMahlerMeasure.lean#L110-L133) | `integerLogDiscriminantLeMahler` |

This is a logarithmic polynomial discriminant bound, not a number-field
generator bound, a Szpiro estimate, or a consecutive square-value
theorem. [CheckIntegerLogBound.lean](CheckIntegerLogBound.lean) checks
both original theorem types and binder modes after expanding the one
alias, audits axioms, and requires actual proof use of the translated
transport and complex bound, without any dependence on the original
proof module.

```sh
python3 scripts/check_examples.py Notes/MahlerDiscriminant --plan
lake env python3 scripts/check_examples.py Notes/MahlerDiscriminant --record
python3 scripts/check.py
```
