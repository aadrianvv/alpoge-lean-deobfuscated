# Why periodization samples the Euclidean Fourier transform

Let $Q=(0,1]^\iota$. The translates $Q+k$ for $k\in\mathbb Z^\iota$
are disjoint and cover $\mathbb R^\iota$: the unique translate containing
$x$ has $k_i=\lceil x_i\rceil-1$. The upper endpoint is included, so the
same rule works when a coordinate of $x$ is an integer. Translation
preserves Lebesgue measure. Thus for an integrable function $g$,
$$
  \sum_{k\in\mathbb Z^\iota}\int_Q g(t+k)\,dt
    =\int_{\mathbb R^\iota}g(u)\,du.
$$

At frequency $n\in\mathbb Z^\iota$, let
$\chi_n(t)=\exp(-2\pi i\sum_i n_i t_i)$. The decisive identity is
$$
  \chi_n(t+k)=\chi_n(t)\exp\!\left(-2\pi i\sum_i n_i k_i\right)=\chi_n(t).
$$
So multiplying the periodization by the torus character $\chi_n$
gives the periodization of $g=F\chi_n$. The original product decay
bound makes $F$ integrable, and $\lvert\chi_n\rvert=1$ gives $|g|=|F|$.
Apply the cube formula first to $|g|$: the sum of translated norm
integrals is finite, which is exactly what permits the integral and
infinite sum to be exchanged. Apply it again to $g$ to recover
the Euclidean Fourier integral. This is the $n$th Fourier coefficient
of the given torus periodization.

## Boundary and provenance

The chapter keeps continuity and the stated product bound on $F$,
the periodization identity for $P$, and the sign of the Fourier
character. It does not construct $P$, assume or establish summability
of its Fourier coefficients, or perform Fourier inversion.
[The next archived proof](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M97677.lean#L17-L25)
uses the coefficient identity at line 20 and supplies the separate
summability hypothesis before invoking torus Fourier reconstruction
([Reading Edition, lines 23–31](../../Edition/P/Analytic/T/TorusPoissonSummation.lean#L23-L31)).

These are readable proofs adapted from Alpöge, Anonymous and Claude's
[project-zeros P.M89254](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M89254.lean#L7-L121).
The project-zilber-pink copy is byte-identical.

| Proof step | Archive | [Reading Edition](../../Edition/P/Analytic/T/TorusFourierCoefficients.lean) | Here |
|---|---|---|---|
| Label a half-open interval | w524230, 7–13 | mem_Ioc_iff_ceil_eq, 13–19 | memLatticeInterval_iff_ceil |
| Unfold the integral over lattice cubes | w878238, 15–54 | hasSum_integral_unit_cube_translates, 21–60 | integralUnfoldsOverUnitCubes |
| Compute the torus Fourier coefficient | w963383, 56–121 | fourierCoeff_periodization_eq_integral, 62–127 | fourierCoefficientOfPeriodization |

The two helpers remain private. [Check.lean](Check.lean) finds them
through the proof bodies, compares all three full types by kernel
reflexivity at matching universe parameters, and checks the actual
cube partition, the integer-shift phase and the integration/sum exchange.
The production proof imports Mathlib only, not the original proof.

~~~sh
lake env python3 scripts/check_examples.py Notes/TorusPeriodization
~~~
