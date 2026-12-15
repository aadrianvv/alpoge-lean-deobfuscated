# How does the Gaussian's first Fourier moment follow from its derivative?

For real `y > 0` and frequency `b`, write
`u(x) = exp(-π*y*x²) * exp(-2*π*i*b*x)`. The phase has modulus one, so
both `u` and `x*u` are integrable. This example evaluates those two
integrals.

The decisive expression is
$$
u'(x)=(-2\pi yx-2\pi i b)u(x).
$$
The derivative is integrable because it is a linear combination of the
two integrable functions. The whole-line fundamental theorem for an
integrable function with integrable derivative gives
$$
0=\int_{\mathbb R}u'
  =-2\pi y\int_{\mathbb R}xu-2\pi i b\int_{\mathbb R}u,
\qquad
\int_{\mathbb R}xu=-\frac{ib}{y}\int_{\mathbb R}u.
$$

To evaluate the unweighted integral, use Mathlib's quadratic Gaussian
formula with `a = π*y` and `c = -2*π*i*b` in the exponent `-a*x²+c*x`.
Its prefactor is `(π/a)^(1/2) = y^(-1/2)` and its exponent shift is
`c²/(4*a) = -π*b²/y`. Multiplying by the first-moment factor gives
$$
\int_{\mathbb R}u=y^{-1/2}e^{-\pi b^2/y},\qquad
\int_{\mathbb R}xu=-i b\,y^{-3/2}e^{-\pi b^2/y}.
$$
At zero frequency the first moment vanishes, as it should for an odd
integrand.

## Source and replay

These are readable proofs of the original Alpöge–Anonymous–Claude results
in project-zeros
[`P.M21635`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21635.lean).
The archive has an identical project-zilber-pink copy. The adapted proof
isolates the first-moment relation before evaluating either integral; the
Mathlib whole-line theorem supplies the vanishing boundary terms rather
than rebuilding the two limits.

| Original project-zeros declaration | Reading Edition | Teaching declaration |
| --- | --- | --- |
| [19–27, `w583219`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21635.lean#L19-L27) | [25–33, `integrable_gaussian_phase`](../../Edition/P/Analytic/O/OneDimGaussianFourier.lean#L25-L33) | `integrableGaussianPhase` |
| [29–50, `w091129`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21635.lean#L29-L50) | [35–56, `integral_gaussian_phase`](../../Edition/P/Analytic/O/OneDimGaussianFourier.lean#L35-L56) | `integralGaussianPhase` |
| [83–95, `w975814`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21635.lean#L83-L95) | [89–101, `integrable_mul_gaussian_phase`](../../Edition/P/Analytic/O/OneDimGaussianFourier.lean#L89-L101) | `integrableTimesGaussianPhase` |
| [97–146, `w824421`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M21635.lean#L97-L146) | [103–152, `integral_mul_gaussian_phase`](../../Edition/P/Analytic/O/OneDimGaussianFourier.lean#L103-L152) | `integralTimesGaussianPhase` |

The real-place factors of the mixed-space computation use all four in
[`P.M35719:39–66`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M35719.lean#L39-L66).
This chapter does not evaluate the complex-place factors or the mixed-space
transform.

The replay checks the complete original theorem types, the standard axioms,
and the actual use of the derivative step, independently of the old proof
module. It uses ordinary imports because the source predates the module
system.

```sh
lake env python3 scripts/check_examples.py Notes/GaussianFourierFirstMoment
```

At the complex places, the same mixed-space argument instead uses the [unweighted complex-plane Gaussian](../ComplexGaussianFourier/README.md). Neither note assembles the mixed-space product.
