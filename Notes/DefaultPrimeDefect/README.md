# How does one bound cover both prime-selection cutoffs?

The archived arithmetic step in [project 03, P.M79380:8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M79380.lean#L8-L24) chooses `P = k + 2` and turns the previous height–conductor estimate into the bound `2^((k+2)^80)`.

The expression that matters is the earlier exponent
`2^85 · (P^7 · n^2 · n)`. Because `P ≥ 3`, the fixed factor `2^85` costs at most `P^70`. Replacing each `n` by `P` leaves `70 + 7 + 2 + 1 = 80`.

In the prime-selection statement, set the independent size parameter `a` to `k`. Then use this numeric inequality **twice**. Raising the minimum height restricts the allowed `J`. Raising the coefficient multiplier restricts the allowed polynomials, because the coefficient log-height is nonnegative. At the same allowed input, the output prime test does not change.

The proof concerns only the chosen scale and threshold transfer. The prior height–conductor estimate and genuine uniform selector remain hypotheses. It does not construct an annihilator or establish validity of the fixed Skolem arithmetic input. The public checker checks the written contracts and standard axioms, and uses the existing `FiniteBound`, `UniformFiniteBound` and `FiniteBoundMonotone` in [the rational abc reading](../../RationalAbc/LargeCase.lean), rather than duplicating their definitions.

The original is by Levent Alpöge, Anonymous, and Claude in the [MIT source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). See [Reading Edition:14–30](../../Edition/P/Arithmetic/D/DoubleExponentialPrimeDefectBound.lean#L14-L30) for the numerical step and its original prime-selector application.

```sh
lake env python3 scripts/check_examples.py Notes/DefaultPrimeDefect
```
