# Why do the power and the dilated twist agree modulo a prime?

Let \(q=\exp(2\pi i\tau/p)\). The original hypothesis gives a shifted expansion
\(q^A f(\tau)=\sum_{n\ge0}\beta_n q^n\) with coefficients in the cyclotomic
integer subring \(S\subset\mathbf C\). A second, supplied expansion of \(f'\)
has coefficients \(\sigma(\beta_n)\), where the complex field automorphism
\(\sigma\) raises the generating root of unity to its \(\ell\)-th power.

Raising \(f\) to the \(\ell\)-th power multiplies the shift \(A\) by \(\ell\).
Replacing \(\tau\) by \(\ell\tau\) also multiplies the shift by \(\ell\) and
sends \(q^n\) to \(q^{\ell n}\). Thus the two shifted series may be subtracted
without changing their common shift. The theorem says that **each resulting
coefficient** lies in \(\ell S\), not that the complex values are integers
or that the two analytic functions are equal.

## Where the coefficient congruence comes from

For \(\Phi=\sum_n\beta_nX^n\), reduce coefficients to \(S/(\ell)\). In this
quotient, the single power-series identity is
\[
  \overline{\Phi}^{\,\ell}
    = \operatorname{map}(\operatorname{Frob}_{\ell})
        \bigl(\overline{\Phi}(X^\ell)\bigr).
\]
At index \(n\), its coefficient is \(\overline{\beta_{n/\ell}}^{\,\ell}\)
if \(\ell\mid n\), and zero otherwise. The proof uses the power-series
Frobenius identity directly: it does not truncate to a polynomial at \(n+1\)
and then transport the selected coefficient back. In the general sublemma
over a commutative ring, if \(\ell\) is a unit the ideal \((\ell)\) is the
whole ring; otherwise the quotient has characteristic \(\ell\).

For example, modulo \(3\) the terms of degrees \(1\) and \(2\) of
\((1+2X)^3\) vanish, and the degree-\(3\) coefficient is \(2^3\equiv2\).
This illustrates the two index cases without assuming any particular
analytic expansion.

The unchanged scalar cyclotomic lemma gives
\(\sigma(\beta_m)-\beta_m^\ell\in\ell S\). Insert that congruence at the
same indices as the dilation, with zeros at the others. If \(c_n\) is the
coefficient of \(\Phi^\ell\), \(t_n\) that of the dilated twist, and \(d_n\)
the common Frobenius coefficient, the decisive subtraction is
\[
 (c_n-d_n)-(t_n-d_n)=c_n-t_n\in\ell S.
\]
There is no need to choose and manipulate two divisibility witnesses
inside the analytic proof.

Finally, the analytic product lemma matches each formal convolution term
with the absolutely summable Cauchy-product term using \(q^{i+j}=q^i q^j\).
Induction handles powers. The last step subtracts the two actual shifted
sums, not just their formal coefficients.

## What is checked?

All five statements keep the original argument order, universes, and
binder modes, including the commutative-ring generality of the formal
coefficient lemma. The endpoint still requires \(p,\ell\) prime, the
given automorphism action on the generator, coefficients in \(S\), and both
shifted expansions. The proof retains the Edition absolute-summability,
positive-integer dilation, and scalar cyclotomic congruence proofs; it does
not prove those three inputs again or assume the congruence it concludes.
It does not prove a later Kronecker or modular-polynomial congruence.

| Step | Project 04 archive, P.M89716 | Edition |
| --- | --- | --- |
| Cauchy product | 11–30, w899367.v987280 | 16–35 |
| Exponent induction | 32–45, w899367.v550853 | 37–50 |
| Formal coefficient congruence | 47–67, w971019 | 52–72 |
| Cast ideal multiples | 69–72, w095856 | 74–77 |
| Subtract power and twist | 74–105, w431735.w206003 | 79–110 |

The actual comparison source is
[the shifted q-series Edition module](../../Edition/P/Consequences/F/FrobeniusCongruenceForShiftedQSeries.lean).
The final congruence is used in project 04 at P.M99651:55 and P.M29936:110.
The project 06 and 07 copies are sibling editions, not additional theorems
translated here.

From the repository root, replay on the pinned toolchain with:

~~~sh
lake env python3 scripts/check_examples.py Notes/ShiftedQSeriesFrobenius
~~~

The checker imports the actual Edition source, checks five complete types
by kernel definitional equality, and checks declaration ownership, binder
modes, standard axioms, and proof use. The teaching proof does not depend on
the five original proof bodies.
