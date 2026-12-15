# Bound an exponent using a vanishing power sum

This passage adapts
[project-03 P.M18667, lines 10–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M18667.lean#L10-L90).
It proves the recurrence exponent bound *from* six input estimates, not
those estimates themselves. At least one polynomial evaluation must
be nonzero; the all-zero-evaluation case is a different branch of the
Skolem argument.

At a zero of a nondegenerate exponential polynomial, select the ratio
of two distinct bases supplied by the vanishing-sum estimate. Since the
ratio is nonzero and not a root of unity, the non-torsion height gap
turns the bound for its power into a bound for the absolute exponent
$u$. Summing the polynomial-evaluation height estimates gives
$u \le aX + b\log(u+1)$, where $X$ is one plus the input height and
log discriminant. The supplied logarithmic inequality yields
$u \le 2aX + b^2 \le (2a+b^2)X$ because $X\ge1$.
This explains the sum and square in the unchanged natural-number
[coefficient formula](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M35475.lean#L34-L35).

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w781877`, 10–90 | `rec_bound_of_power_sum_estimates` | `exponentialZerosBoundedByPowerSumHeights` |

There are two distinct arithmetic inputs to the Skolem reductions:

- [The exponent bound](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L86-L99)
  is the output of this passage. [P.M48687, lines 124–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M48687.lean#L124-L128)
  supplies the six estimates, and [P.M21545, lines 52–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M21545.lean#L52-L53)
  specializes it.
- [The generator discriminant bound](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44426.lean#L139-L144)
  bounds the log discriminant by the height of a generating tuple. Its
  coefficient is $2d^3$, proved in [P.M36681, lines 400–494](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L400-L494)
  and supplied at [P.M21545, line 62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M21545.lean#L62).
  This is not the non-torsion height gap used inside the exponent bound.

[P.M59839, lines 9–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M59839.lean#L9-L26)
also checks computability of both specialized bounds. Neither that
computability proof nor the separate generator estimate is imported here.

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
python3 scripts/check_examples.py SkolemZero --plan
lake env python3 scripts/check_examples.py SkolemZero
