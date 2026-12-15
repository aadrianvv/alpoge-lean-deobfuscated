# Factorial periods for bounded integer moduli

This passage adapts all of [project-03 P.M51177, lines 8–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M51177.lean#L8-L64).
If a nonzero integer modulus has absolute value at most F, adding a multiple
of F! to any exponent at least F leaves an integer power unchanged modulo
that modulus. The statement does not assert that F! is the minimal period.

At a prime power dividing the modulus, a base divisible by the prime
already has a large enough power to give zero. Otherwise the base is a unit;
Euler's theorem gives a period dividing F!. The `ZMod` prime-power criterion
gives the unit case using the magnitude of the base, and the proof then
restores the sign. Induction over coprime factors joins the two cases.
For instance, modulo 6 the base 2 is not a unit, but its powers are zero
modulo 2 and periodic modulo 3.

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w537816`, 8–51 | `dvd_pow_mul_factorial_period` | `smallNaturalModulusDividesFactoredDifference` (private) |
| `w794305`, 53–64 | `pow_periodic_mod_bound` | `factorialStepPreservesIntegerPowers` |

The [shared predicate](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M82179.lean#L113-L115)
is unchanged. The two new private helpers isolate the prime-power branch
and its unit test. The theorem supplies the congruence-preserving exponent
reduction in [P.M55550, lines 40, 45, and 50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55550.lean#L36-L50).

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
(
  set -e
  lake build +P.Roth.P.PowerPeriodicityModuloSmallInteger
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/PowerPeriod"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/PowerPeriod/FactorialPeriod.olean" PowerPeriod/FactorialPeriod.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      PowerPeriod/CheckFactorialPeriod.lean
  ' sh "$tmp"
)
```

This builds the original comparison module and its five-module Edition
definition closure plus Mathlib, not the downstream solution-bound
development. The checker verifies the exact value of the shared predicate
and the entire types of both original declarations, including the private
lemma. It reports their axiom dependencies and rejects any nonstandard axiom
or any transitive dependency on a declaration from the
[original proof module](../Edition/P/Roth/P/PowerPeriodicityModuloSmallInteger.lean).
The teaching file only imports the shared specification. The replay does not
change the default Lake target or the Edition build records.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49505142868) passed the exact type, standard-axiom and proof-dependency checks.

The companion [matrix denominator argument](../RationalImage/README.md) explains the preceding integral-lift step in the same recurrence calculation.
