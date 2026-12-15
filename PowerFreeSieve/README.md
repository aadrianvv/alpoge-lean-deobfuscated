# An explicit CRT bijection for filtered residue boxes

Take positive coprime moduli `a` and `b`. A vector in the residue box
modulo `a*b` maps to the pair of its vectors of remainders modulo
`a` and modulo `b`. Conversely, for each coordinate the canonical CRT
lift is the unique integer in `[0,a*b)` with the two prescribed
remainders. The two filtered small boxes are therefore in bijection
with the filtered large box; their counts multiply.


| Archive | Reversible Edition | Adapted theorem |
|---|---|---|
| [P.M19267, 33–61][archive], `w288985` | [ChineseRemainderPowerFreeCubeCounts, 38–66][reading], private `card_residue_cube_coprime_product` | `PowerFreeSieveTeaching.cardCoprimeResidueBoxProduct` |

The original deduces surjectivity by comparing the sizes of the whole
unfiltered boxes. The rewrite constructs the preimage directly with
Mathlib's `Nat.chineseRemainder`, then counts by one filtered
bijection. It does not need the power formula for the size of an
unfiltered box. Modulus 1 and zero coordinates remain allowed.

[The archive uses the lemma at line 101][use] to add a prime-power
condition in the counting induction; the product feeds the public
local-density formula. These later proofs are outside the packet.

## Exact replay on the pinned checkout

Use the repository's Lean 4.34.1 toolchain and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The original source has
eight named Edition modules in its transitive cone, including itself;
its chain ends at umbrella Mathlib. From the checkout root:

```sh
# Skip the cache command if the Mathlib oleans are already present.
lake exe cache get Mathlib
lake build '+P.Consequences.C.ChineseRemainderPowerFreeCubeCounts:olean'

lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/PowerFreeSieve"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/PowerFreeSieve/CoprimeResidueBoxes.olean" \
  PowerFreeSieve/CoprimeResidueBoxes.lean
lean -DwarningAsError=true PowerFreeSieve/CheckCoprimeResidueBoxes.lean
SH
```

The checker compares the actual private Edition theorem to the
adapted theorem up to binder names, preserving implicit and instance
binders. It checks both axiom sets and rejects any transitive dependency
on an original P.M19267 declaration in the adapted proof. The proof
file itself imports only Mathlib; a proof-only portability check needs
none of the Edition dependencies.

A bounded Lean 4.35.0 fixture compiled the unchanged archive theorem
body and its preceding local helpers under the small Mathlib imports,
matched the adapted type with warnings as errors, and reported
`propext`, `Classical.choice` and `Quot.sound` on both sides. This is
not the pinned Edition comparison or the module-level isolation audit.

[archive]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M19267.lean#L33-L61
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/840127d24e7ca25c41272eaad29f31d4260c0ccc/Edition/P/Consequences/C/ChineseRemainderPowerFreeCubeCounts.lean#L38-L66
[use]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M19267.lean#L101

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507441845) passed exact comparisons, standard axioms only, and the proof dependency audit.
