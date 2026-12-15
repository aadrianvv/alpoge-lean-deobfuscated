# Why does the selected Picard fixed point depend analytically on the parameters?

Let `p = (y,c)` consist of the initial value and the polynomial coefficient
vector. The Picard operator sends a continuous path `x` to the path
$$
P_{y,c}(x)(t)=y+\int_0^t \sum_i c_i F_i(x(s))\,ds.
$$
The theorem assumes an already selected fixed point `X(p)`, its uniqueness
inside the prescribed closed path ball, and a Lipschitz bound of `1/2` on
the open path ball. It proves analytic dependence inside the open
parameter bounds; it does not construct the fixed points or prove the
contraction estimate.

The decisive equation is for the residual `R(p,x) = x - P_p(x)`, not for
the as yet undifferentiated selection:
$$
D_xR(p_0,x_0) = I - D_xP(p_0,x_0),\qquad x_0=X(p_0).
$$
At the interior point `x₀`, the Lipschitz estimate implies
`‖D_x P(p₀,x₀)‖ ≤ 1/2 < 1`. The Neumann-series criterion makes
`I - D_x P(p₀,x₀)` invertible, so the analytic implicit function theorem
gives a local branch of residual zeros.

That branch starts at `x₀`, so continuity keeps it inside the same open
path ball near `p₀`. The strict bounds on the parameters also persist.
The original uniqueness hypothesis now identifies the implicit branch
with `X` on that neighborhood. This last step is what transfers
analyticity to the given selection rather than just to some fixed point.

## Source and replay

This is a readable proof of the original Alpöge–Anonymous–Claude theorem
[project-04 P.M22560:19–61, `w798399`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22560.lean#L19-L61).
Project-01 contains an identical copy. The exact Reading Edition theorem is
[`analyticAt_picard_fixed_point` at lines 24–66](../../Edition/P/Hyperbolicity/A/AnalyticPicardFixedPoints.lean#L24-L66).

The teaching proof first isolates the parameterized contraction/implicit
branch argument, then applies it to the retained
[`PolynomialPicardOperator`](../../Edition/P/Hyperbolicity/P/PolynomialPicardOperator.lean).
It uses that module's actual definition and established joint analyticity
theorem. The scale-radius construction uses the result at
[project-04 P.M00970:16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M00970.lean#L16);
this chapter does not prove that downstream construction.

The checker compares the full original type in the kernel, audits the
operator and implicit branch inputs, and checks that the teaching proof
does not use the imported original proof module. The legacy source files
are imported through ordinary Lean headers.

```sh
lake env python3 scripts/check_examples.py Notes/AnalyticPicardSelection
```
