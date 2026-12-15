# Recover a class value using induced characters

Let $G$ be finite, fix $\sigma\in G$, and set $H=\langle\sigma\rangle$.
The goal is to recover $D(\sigma)$ from sums over $G$ and over the
complex characters of $H$. The theorem only needs $D$ to be constant
on the conjugacy class of this one element.

1. **Form one kernel.** Weight each $\operatorname{Ind}_H^G\psi(g)$ by the
   conjugate of $\psi(\sigma)$, then sum over $\psi$. Every character of
   a finite group takes values in roots of unity of order dividing the
   group order, so this is an ordinary finite sum.
2. **Use support, not the value of the kernel on its support.** The
   retained cyclic orthogonality identity makes the kernel zero away
   from the conjugacy class. On that class $D(g)=D(\sigma)$. Either
   way, $K_\sigma(g)D(g)=K_\sigma(g)D(\sigma)$.
3. **Compute the total mass independently.** Sum $K_\sigma(g)$ over
   $g$ and interchange the two finite sums. The retained
   induced-character average kills every nontrivial $\psi$; the
   trivial character contributes exactly $|G|$. Thus the original
   weighted sum is $|G|D(\sigma)$.

The two character laws are the original hypotheses, not new conclusions.
The archive applies the result to the Frobenius logarithmic series at
P.M78042:322–325 using its conjugation invariance. This example does not
prove that invariance, the analytic continuation, the later
logarithmic-derivative decomposition, or any zero statement.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Archived P.M78042](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M78042.lean) is project-zeros in part 12. Its [reading edition](../../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean) contains these same steps:

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `finiteCharacterIndex` | 23–30, `w828331` | 29–36 |
| `finiteCharacterEnumeration` | 38–41, `w682633` | 44–47 |
| `classKernel` | extracted from 100–103 | extracted from 106–109 |
| `kernelUsesOnlyChosenClass` | 100–111 | 106–117 |
| `kernelTotalMass` | 99 and 112–123 | 105 and 118–129 |
| `recoverClassValueByInducedCharacters` | 95–137, `w283381` | 101–143 |

The rewrite factors a repeated character sum into a kernel and separates
its support from its mass. The finite-dual proof uses injectivity of
restriction to roots of unity instead of surjectivity of the inclusion
on homomorphisms. The retained definitions and two laws come from
P.M41277:12–24,40–44,51–53. The [Euler derivative example](../../EulerDerivative/)
translates a later, separate passage, P.M78042:143–166.

The checker compares the actual statements, including the finite
enumeration by definitional equality, checks the standard axiom allowlist,
and audits the two named proof steps without reusing the original proof
module. The original module is a comparison input, not an import of the
teaching proof.

```sh
lake env python3 scripts/check_examples.py Notes/CyclicClassFunctionInversion --plan
lake env python3 scripts/check_examples.py Notes/CyclicClassFunctionInversion
```
