# The Fourier transform of a Gaussian on the complex plane

For $y>0$ the two claims are integrability and the identity
$$
\int_{\mathbb C} e^{-2\pi y|z|^2}\,e^{-4\pi i\operatorname{Re}(zb)}\,dz
  = \frac{1}{2y}\,e^{-2\pi |b|^2/y}.
$$
The phase here uses $zb$, not $z\overline b$. This matters when
applying a real inner-product theorem to $\mathbb C$.

1. **Match the phase convention.** The real inner product on
   $\mathbb C$ satisfies
   $\langle\overline b,z\rangle_{\mathbb R}=\operatorname{Re}(zb)$.
   The decisive rewrite is
   $$
   e^{-2\pi y|z|^2}e^{-4\pi i\operatorname{Re}(zb)}
     =\exp\!\left(-A|z|^2+B\langle\overline b,z\rangle_{\mathbb R}\right),
   \qquad A=2\pi y,\quad B=-4\pi i.
   $$
2. **Apply the Gaussian integral.** The real part of $A$ is positive.
   The real dimension is two, so the general Gaussian prefactor
   $(\pi/A)^{\dim_{\mathbb R}/2}$ is simply $\pi/A=(2y)^{-1}$.
3. **Normalize the exponent.** Since $i^2=-1$,
   $B^2=-16\pi^2$ and $B^2/(4A)=-2\pi/y$.
   Conjugation does not change $|b|$.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-zeros P.M51098](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M51098.lean)
is in part 12; the project-zilber-pink copy in part 13 is byte-identical.
The [reading edition](../../Edition/P/Analytic/C/ComplexPlaneGaussianFourier.lean)
retains the same statements.

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `gaussianWithBilinearPhaseIntegrable` | 26–30, `w876079` | 31–35 |
| `integralGaussianWithBilinearPhase` | 32–50, `w720285` | 37–55 |

The phase and positivity helpers come from archive 9–24 (Edition
14–29). The proof separates the two exponent rewrites, the
two-dimensional prefactor, and the normalization of the signed
frequency square.

The [mixed-space proof](../../Edition/P/Analytic/M/MixedSpaceGaussianFourierTransform.lean)
P.M35719 uses both local factors. At a selected real place it invokes
the P.M21635 first-moment integrability and transform at 41 and 58
(Edition 47 and 64); an unselected real place uses the plain
one-dimensional Gaussian. At a complex place it invokes the two
unweighted theorems above at 49 and 73 (Edition 55 and 79).
The real first moment is a companion, not an import or hypothesis of
the complex-plane proof. Neither chapter proves the mixed-space
product assembly.

The checker compares both exact types, checks the standard axiom
allowlist and the named phase and Gaussian inputs, and rejects reuse
of the original proof module.

```sh
lake env python3 scripts/check_examples.py Notes/ComplexGaussianFourier
```

The [real first-moment note](../GaussianFourierFirstMoment/README.md) treats the selected real places. Neither note assembles the later mixed-space product.
