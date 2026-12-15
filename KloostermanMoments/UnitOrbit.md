# A prime Kloosterman fourth power from the unit orbit

Let `Sₙ(a,b)` be the modular Kloosterman sum in [the fourth-moment chapter](FourthMoment.md).
For a unit `u`, the change of variable `x ↦ ux` gives
`Sₙ(u·a,b) = Sₙ(a,u·b)`. If `h` is a unit and `t = hk`, then

- `Sₙ(h,k) = Sₙ(1,t)`;
- all pairs `(u,u⁻¹t)` have the same value `Sₙ(1,t)`;
- distinct units give distinct pairs, by their first coordinates.

For example, modulo 5 and with `t = 2`, the graph consists of
`(1,2), (2,1), (3,4), (4,3)`. The Lean proof sums the nonnegative fourth
power over this graph as one finite subset of all frequency pairs.
Thus the total fourth moment includes at least one copy of
`|Sₙ(h,k)|⁴` for every unit, without any restriction to prime `n` yet.

For prime `p`, every nonzero frequency is a unit and there are `p−1`
units. The [total moment bound](FourthMoment.md) is
`3p²(p−1)²`. Dividing by the positive `p−1` gives
`|Sₚ(h,k)|⁴ ≤ 3p²(p−1) ≤ 3p³` when `h ≠ 0`. Inversion of the
summation variable swaps the coefficients, so the same bound holds
when only `k` is known nonzero. The source also takes a real fourth
root; that final estimate is outside this chapter.

## Source and correspondence

Original: [Alpöge–Anonymous–Claude source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
[part 6](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part6of14.tar.gz),
`Arithmetic/project-04/src/P/M88689.lean`
([line-numbered mirror, 11–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88689.lean#L11-L65)).
Projects 06 and 07 have the same file in part 8.

| Original lines | What the teaching proof changes |
| --- | --- |
| 14–40 | Replaces the two restrictions of a nested sum by the injective graph `unitProductGraph` and one subset comparison in `unitOrbitFourthPowerLeMoment`. |
| 41–47 | Reuses `primeFourthMomentBound`; this is the exact fourth moment and the previously checked reciprocal-sum count, not a second counting proof. |
| 11–12, 48–58 | `primeFourthPowerLeOfLeftNe` matches private `w381935`; it makes the cancellation of `p−1` visible. |
| 60–65 | `primeKloostermanFourthPowerLe` matches `w467965`. |
| P.M18736:12–23 | `swapCoefficients` and `rescaleCoefficients` match `w616003` and `w051101`; the latter separates the reciprocal-phase cancellation. |

The later source conclusion `w483237` (P.M88689:67–88) is used by
[P.M67716:46–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67716.lean#L46-L63)
for the coprime-factor extension. Neither that real-power conclusion
nor the composite-modulus estimate is asserted here.

`CheckUnitOrbit.lean` checks the value of the sum definition; the exact
types and binder modes of the two bounds and the two reindexing identities;
and standard axioms only. It also checks that the public bound depends
on the readable orbit, moment, and count and not on a proof from the
original Edition files.

```sh
python3 scripts/check_examples.py KloostermanMoments --plan
lake env python3 scripts/check_examples.py KloostermanMoments
