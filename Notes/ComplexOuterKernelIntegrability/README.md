# Why is the outer complex kernel integrable?

In the height-sharpness example, the substitution $w=z/(4t)$ puts the
moving pole at $-1$. The outer region $|w|>1/2$ removes the pole at
zero. This chapter proves integrability on the complex plane of the
remaining model kernel:
$$
\mathbf{1}_{\{|w|>1/2\}}\frac{1}{|w|^2|w+1|}.
$$

Near $-1$, the first inverse-square factor is at most 4. In real
dimension two, a reciprocal distance is integrable on a ball. A general
version handles distance to any complex center with power $p<2$, by
translating the norm-power estimate at zero.

Away from that ball, put $a=|w|$ and $b=|w+1|$. Both are at least
$1/2$, and the triangle inequality gives $a\le b+1$. Thus
$1+a\le3a$ and $1+a\le5b$. Multiplying the square of the first
inequality by the second yields $(1+a)^3\le45a^2b$. The reciprocal
kernel is then at most $45(1+a)^{-3}$, integrable at infinity in real
dimension two.

## Sources and replay

| Original project-03 declaration | Reversible Edition | This chapter |
| --- | --- | --- |
| [P.M61702:11–25, `w997550`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M61702.lean#L11-L25) | [16–30, `integrable_ball_norm_sub_rpow_neg`](../../Edition/P/AbelianHeights/C/ComplexIntegralWithThreeSingularities.lean#L16-L30) | `integrableBallPower` |
| [P.M61702:118–167, `w842813`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M61702.lean#L118-L167) | [123–172, `integrable_shifted_inverse_tail`](../../Edition/P/AbelianHeights/C/ComplexIntegralWithThreeSingularities.lean#L123-L172) | `integrableShiftedInverseTail` |

These are adapted from the original Alpöge–Anonymous–Claude proof.
[P.M61702:242–257](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M61702.lean#L242-L257) uses the outer kernel as one
integrable term of the rescaled majorant. The [height guide](../../Guides/HeightConjecture.md)
explains the split and how the coefficients scale. This chapter does
not prove the inner comparison, the three-pole bound or height
sharpness.

[Proof.lean](Proof.lean) imports only Mathlib. [Check.lean](Check.lean)
imports the unchanged Edition, compares both full theorem types, and
checks declaration origins, dependencies and axioms. No archive replay
fixture is included.

~~~sh
python3 scripts/check_examples.py Notes/ComplexOuterKernelIntegrability --plan
lake env python3 scripts/check_examples.py Notes/ComplexOuterKernelIntegrability
~~~
