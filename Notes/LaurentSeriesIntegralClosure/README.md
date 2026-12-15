# Why a finite separable Laurent extension is again a Laurent-series field

Let $k$ be algebraically closed and $K/k((X))$ finite separable. The
archived theorem constructs a **ring isomorphism** $K\cong k((X))$
that fixes the embedded coefficients from $k$. Under this isomorphism,
being integral over the original $k[[X]]$ is exactly the same as
having no negative powers in the new power-series coordinate.

1. **Find the maximal ideal.** In the integral closure $B$, the
   extended parameter ideal $J=(X)B$ is nonzero, proper, and complete.
   Pick a maximal ideal $\mathfrak m$. The Dedekind factorization
   writes $J=\mathfrak m^e I$ with $I$ coprime to $\mathfrak m$.
   Write $a+b=1$ with $a\in\mathfrak m^e$ and $b\in I$.
   The residue of $a$ modulo $J$ is idempotent. Lift it in $B$;
   since $B$ is a domain, the lift is $0$ or $1$. A lift of $1$
   would put $1$ in $\mathfrak m$, and a lift of $0$ forces $I=B$.
2. **Choose a new parameter.** The equality $J=\mathfrak m^e$
   gives completeness at $\mathfrak m$. The local Dedekind domain
   is a discrete valuation ring. A chosen uniformizer $s$ gives an
   evaluation map $E:k[[X]]\to B$ sending the **new** formal variable
   to $s$. It is injective because nonzero power series are a power
   of $X$ times a unit. The residue map is onto because the residue
   field is integral over the algebraically closed field $k$.
   Completeness lifts that residue-level surjectivity to $E$.
3. **Pass to fractions.** The isomorphism $E$ extends to the fraction
   fields. Its inverse maps exactly the elements of $B$ to power
   series, giving the original integrality criterion.

The result does not assert that the old Laurent-series parameter is fixed. For example
in characteristic zero, the embedding $k((t))\to k((s))$ given by
$t\mapsto s^e$ with $e>1$ can be ramified even though $k((s))$ is itself again a
Laurent-series field over $k$.

## Source and replay

Original mathematics by Alpöge, Anonymous, and Claude.
[Project-zilber-pink P.M94728](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M94728.lean)
is in part 14. We retain its earlier evaluation, precompleteness, and
idempotent-lifting facts (10–45; [reading edition](../../Edition/P/PureShimura/F/FiniteExtensionsOfLaurentSeriesFields.lean)
16–51) as the exact lower-level library.

| Teaching declaration | Archive lines and original name | Reading edition lines |
| --- | --- | --- |
| `completeIdealIsMaximalPower` | 47–65, `w857491` | 53–71 |
| `powerSeriesPresentationOfFiniteDedekindExtension` | 69–98, `v048702` | 75–104 |
| `finiteSeparableLaurentPresentation` | 100–117, `w172340` | 106–123 |

The [étale-chart curve lift](../../Edition/P/PureShimura/P/PadicCurveLiftsThroughEtaleCharts.lean#L74-L76)
at P.M42164:68–70 uses both the integrality criterion and the agreement
on constants. P.M36556:5 repackages the same theorem as an input to a
later construction. Neither of those larger results is translated here.

The checker compares all three types with the actual reading-edition
proofs, verifies standard axioms and the named proof inputs, and rejects
uses of any original-module declaration except the four stated lower
helpers.

```sh
lake env python3 scripts/check_examples.py Notes/LaurentSeriesIntegralClosure
```
