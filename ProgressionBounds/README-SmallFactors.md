# Small factors supply the short-window premise

For each index, charge `k^6` if `r(i)^5 > k^6` and charge `1` otherwise.
The charge is always at most `r(i)^5`: this uses positivity for an
index of the second kind. The product of all charges is
`k^(6 * number_of_large_factors)`, so the product bound gives a budget
for the number of large factors. With `floor(k/2)` indices, at least
`floor(k/20)` are small-factor indices under the stated threshold.

Original mathematics: Levent Alpöge, Anonymous and Claude, project 05.

| Archive | Reversible Edition | Adapted theorem |
|---|---|---|
| [P.M52053, 10–32][large], `w761597` | [ExplicitSmallFactorCount, 15–37][reading], private `large_factor_count_mul_six_le` | `largeFactorCountFromProductBudget` |
| [P.M52053, 34–45][small], `w705546` | lines 39–50, `small_factor_count_of_explicit_bound` | `manySmallFactorsOfExplicitBound` |

## The handoff to the merged window proof

[P.M10450, 72–79][handoff] takes `s = Ico a k` and `k-a = floor(k/2)`.
It filters these indices by `r(i)^5 ≤ k^6` to form `G`, then calls
the [merged window lemma][window] from P.M10770 with `W = 600` and
`N = 30`. The needed strict inequality is
`(30-1) * (floor((k-a)/600)+1) < G.card`. Because
`floor((k-a)/600) = floor(k/1200)`, this is exactly what the small-factor
count proves. The replay file ends with a checked Lean example of this
composition. It does not prove the subsequent progression-endpoint bound.

## Exact replay on the pinned checkout

Use the repository's Lean 4.34.1 toolchain and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The original source imports
a chain of seven Edition modules including itself, ending at umbrella
Mathlib. From the checkout root:

```sh
# Skip the cache command if the Mathlib oleans are already present.
lake exe cache get Mathlib
lake build '+P.Consequences.E.ExplicitSmallFactorCount:olean'

lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/ProgressionBounds"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/ProgressionBounds/SmallFactors.olean" ProgressionBounds/SmallFactors.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/ProgressionBounds/IntervalPigeonhole.olean" ProgressionBounds/IntervalPigeonhole.lean
lean -DwarningAsError=true ProgressionBounds/CheckSmallFactors.lean
SH
```

The checker compares the actual private and public Edition theorem
types up to binder names, preserving binder modes, and checks standard
axioms on both sides. It rejects any transitive dependency on a
P.M52053 declaration in either teaching proof. The two teaching proof
files themselves do not import the Edition.

A bounded Lean 4.35.0 fixture compiled the unchanged archive theorem
bodies and both teaching proofs with warnings as errors, matched their
types and standard axioms, and checked the `W = 600`, `N = 30`
composition against the merged window theorem body. This is not the
pinned Edition comparison or the module-level isolation audit.

[large]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M52053.lean#L10-L32
[small]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M52053.lean#L34-L45
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/8b8c7c408b8be8934a225d9020dd7e4062c591e7/Edition/P/Consequences/E/ExplicitSmallFactorCount.lean#L15-L50
[handoff]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10450.lean#L72-L79
[window]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/8b8c7c408b8be8934a225d9020dd7e4062c591e7/ProgressionBounds/IntervalPigeonhole.lean#L27-L30
