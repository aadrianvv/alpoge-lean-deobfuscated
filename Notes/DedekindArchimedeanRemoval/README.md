# Why do the inverse gamma factors introduce no zeros on the right?

Completing Dedekind zeta adds a discriminant power and a gamma factor
for each archimedean place. To reverse that completion, multiply by
$$
A_K(s)=|\operatorname{disc} K|^{-s/2}
       \bigl(\Gamma_{\mathbb R}(s)^{-1}\bigr)^{r_1}
       \bigl(\Gamma_{\mathbb C}(s)^{-1}\bigr)^{r_2}.
$$
The discriminant is nonzero, so its fixed-base power is entire. The
reciprocals of both gamma factors are entire, even at their gamma poles.

At zero both reciprocal gamma factors vanish. This gives a zero of
$A_K$ because at least one exponent is positive:
$r_1+2r_2=[K:\mathbb Q]>0$. The Lean gamma functions are totalized at
the poles; the argument concerns the analytic reciprocals, not a finite
value of the classical gamma functions there. On $\Re s>0$, the real
gamma factor is nonzero. The complex factor is the product of the
real factors at $s$ and $s+1$, both in that half-plane, so all three
factors in $A_K$ are nonzero.

The [next proof step](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33739.lean#L66-L128)
forms $H=\xi_K A_K$. Entirety and $H(0)=0$ let it extend $H(s)/s$ at
zero. Later it uses nonvanishing of $A_K$ to pass a putative zero
back to the completed function, where the symmetry can reflect it.
Both steps remain in the original consumer. This chapter proves
only the facts about $A_K$; it does not supply the functional
equation or a zero-free region for Dedekind zeta.

| Archive: project-zeros P.M33739 | Teaching declaration |
| --- | --- |
| 19–21, `w315215` | `absoluteDiscriminantNonzero` |
| 23–25, `w470266` | `inverseArchimedeanFactor` |
| 27–35, `w989352` | `inverseArchimedeanFactorEntire` |
| 37–47, `w180505` | `inverseArchimedeanFactorAtOrigin` |
| 49–52, `w688789` | `complexGammaFactorNonzero` |
| 54–60, `w271190` | `inverseArchimedeanFactorNonzero` |

[Archive passage](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33739.lean#L19-L60);
[reversible Edition](../../Edition/P/Zeta/I/InverseGammaFactorProperties.lean).
The checker compares the definition's value and all five exact theorem
types, checks standard axioms and requires the new proof steps without
using any of the original factor declarations. Only the checker imports
the reversible reading.

```sh
lake env python3 scripts/check_examples.py Notes/DedekindArchimedeanRemoval --plan
lake env python3 scripts/check_examples.py Notes/DedekindArchimedeanRemoval
```
