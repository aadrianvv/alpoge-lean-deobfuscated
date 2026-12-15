# Why a zero of a local analytic ODE solution forces local vanishing

Suppose $f$ is analytic at $\rho$, $f(\rho)=0$, and $f'=-Vf$
near $\rho$, where $V$ is continuous at $\rho$. The original result
says $f$ is zero on some neighborhood of $\rho$.

If the analytic germ were not zero, factor out the first nonzero
Taylor term:
$$
f(z)=(z-\rho)^{m+1}g(z),\qquad g(\rho)\ne0.
$$
The order is positive because $f(\rho)=0$.

Differentiate the product, substitute the ODE, and cancel
$(z-\rho)^m$ **only for $z\ne\rho$**. The resulting identity is
$$
(m+1)g(z)+(z-\rho)\bigl(g'(z)+V(z)g(z)\bigr)=0.
$$
The left-hand side is continuous at $\rho$, including the derivative
of the analytic factor $g$. Take the punctured limit. The second term
vanishes, leaving $(m+1)g(\rho)=0$, which is impossible. The proof
does not divide by $f$ at its zero or require $V$ to be analytic.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
The public statement is
[project-zeros P.M43013:11–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M43013.lean#L11-L47)
(`w451543`, part 12; the project-zilber-pink copy in part 13 is byte-identical).
The [reading edition](../../Edition/P/ZeroEstimates/A/AnalyticLinearOdeLocalUniqueness.lean#L16-L52)
names it `eventually_zero_of_analytic_ode`.

The rewrite names the punctured identity separately and displays how
the derivative and ODE combine before using continuity. The exact
[archived consumer](../../Edition/P/ZeroEstimates/Z/ZeroFreeStripFromBoxKernelGap.lean#L72-L78)
is P.M69058:69–70, where a hypothetical zeta zero yields a locally
zero germ before the analytic identity theorem is applied. This
example proves the local uniqueness step only, not a zero-free region
or any Riemann hypothesis.

The checker compares the exact theorem type, checks the standard axiom
allowlist and the named factorization, derivative and limit steps, and
rejects reuse of the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/AnalyticOdeLocalUniqueness
```
