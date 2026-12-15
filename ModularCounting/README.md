# Modular unit samples and a Bézout decoder

For a fixed coprime integer pair `(c₀,d₀)`, choose coefficients
`A*c₀ + B*d₀ = 1`. If a pair is congruent to `u*(c₀,d₀)` modulo `M`,
the integer linear combination `A*v₁+B*v₂` is congruent to `u`. This
one decoder proves that the samples chosen from distinct unit labels
are disjoint. There are `M.totient` such labels, and each sample has
at least `n` points, so the union has at least `M.totient * n` points.


| Archive | Reversible Edition | Adapted theorem |
|---|---|---|
| [P.M83299, 8–47][archive], `w261420` | [UnitMultipleResidueClassCounting, 13–52][reading], `ArithmeticResults.exists_large_finset_in_unit_multiple_classes` | `ModularCountingTeaching.combineUnitResidueClasses` |

The new private lemma `bezoutDecodesProduct` extracts the scalar
recovery from archive lines 25–40. The original proves disjointness by
comparing the two coordinates and then working in the residue ring.
The rewrite decodes one arbitrary member of a sample before making
any comparison between samples. The `M = 1` case remains allowed.

[The modular-form application][application] uses the original with
`n = 2*M` to obtain the points needed for its slash-norm bound, which
is outside this packet.

## Exact replay on the pinned checkout

Use the repository's Lean 4.34.1 toolchain and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. There is one Edition
target and no transitive Edition dependencies. From the checkout root:

```sh
# Skip the cache command if these Mathlib oleans are already present.
lake exe cache get Mathlib.FieldTheory.Finite.Basic Mathlib.Data.Nat.Totient \
  Mathlib.Data.ZMod.Basic Mathlib.RingTheory.Coprime.Lemmas Mathlib.Tactic.Choose
lake build '+P.Consequences.U.UnitMultipleResidueClassCounting:olean'

lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/ModularCounting"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/ModularCounting/UnitResidueClasses.olean" \
  ModularCounting/UnitResidueClasses.lean
lean -DwarningAsError=true ModularCounting/CheckUnitResidueClasses.lean
SH
```

The checker compares the actual Edition theorem to the adapted theorem
up to binder names, preserving implicit binder modes. It checks both
axiom sets and rejects any transitive dependency on the original
source module in the adapted proof. The proof file itself imports only
Mathlib. The checker uses private imports for the two proof bodies.

A bounded Lean 4.35.0 smoke using the unchanged archive theorem body
under the small Mathlib imports matched the adapted type with warnings
as errors. Both used only `propext`, `Classical.choice` and `Quot.sound`.
This does not certify the pinned Edition compilation or the module-level
isolation check.

[archive]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-10/src/P/M83299.lean#L8-L47
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/93f76d34bb4f1cde821dca2ea7c4c8725b888bcd/Edition/P/Consequences/U/UnitMultipleResidueClassCounting.lean#L13-L52
[application]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-10/src/P/M84243.lean#L28

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49506278184) passed exact comparisons, standard axioms only, and the proof dependency audit.
