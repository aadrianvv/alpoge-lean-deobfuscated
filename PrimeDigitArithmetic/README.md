# Integer Lucas reduction by canonical remainders

When reducing `choose m (p^j * i)` modulo `p`, use the canonical
nonnegative residue `r = m mod p^(j+i)`, not a large nonnegative shift
of the signed integer `m`. The two relevant periods are `p^(j+i)`
before dividing the top index and `p^i` afterward. Indeed,
`r / p^j = (m / p^j) mod p^i`: divide the Euclidean remainder
decomposition by `p^j` and compare the two quotient decompositions.
Then apply the usual natural-number digit removal to `r`.

For example, with `m = -5`, `p = 3`, `j = 1` and `i = 2`,
the residue before division is `22 mod 27`; its quotient is `7`.
The original quotient `-5 / 3` is `-2` in Euclidean division, whose
residue modulo `9` is also `7`. No signed-binomial identity and
no parity split are needed.

## Exact receipt

The two [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
copies in project 06 (part 7) and project 13 (part 11) are byte-identical.
The [source P.M49038:40–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P/M49038.lean#L40-L53)
is `w357961.w080701.w072085.w403875`. The full SHA-256
`4b2092bdb0d11c803c639af3d9f569241c6c474730e1da84cd0037eb210d217a`
matches the source inventory; the exact excerpt SHA-256
is `bc73860fc448a4172383f0945aef4d64345375e7b8e9894af201889fde1177cb`.
Vandermonde periodicity and ordinary Lucas removal in the same source
(lines 10–21 and 29–38) supply the two ingredients. Closure: one archive
module, Mathlib only.

[P.M53369:20–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P/M53369.lean#L20-L26)
uses the identity at line 26 to convert the scaled lower index back to
a signed integer binomial. The derivative or filtration assembly is
not part of this packet.

[PrimePowerBinomialReduction:41–59](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/43d66ee55c827e44c86c4b5deaee88eea81790be/Edition/P/PrimeCoordinates/P/PrimePowerBinomialReduction.lean#L41-L59)
(blob `aeece95f01581a4736c2a9726980342d378990e5`) and
[PrimePowerBinomialIdentities:45–58](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/43d66ee55c827e44c86c4b5deaee88eea81790be/Edition/P/PrimeCoordinates/P/PrimePowerBinomialIdentities.lean#L45-L58)
(blob `bd0ad19e8fd04cedb11226e85d6708cce646017f`) both prove the
same type by choosing a large enough positive shift. The new proof
uses the remainder and its quotient instead. It keeps the original
characteristic, field and primality hypotheses and every binder.

Refreshed upstream at `43d66ee`, examined the actual changed
files of open #131–134, and searched issue and PR claims for the
original module and both reversible names. No overlap detected.


## Pinned replay

Run from the repository root with its pinned Lean 4.34.1 and warm Mathlib objects:

```sh
lake build '+P.PrimeCoordinates.P.PrimePowerBinomialReduction:olean' \
  '+P.PrimeCoordinates.P.PrimePowerBinomialIdentities:olean'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/PrimeDigitArithmetic"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  strict_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  strict_lean -o "$1/PrimeDigitArithmetic/PrimeDigits.olean" PrimeDigitArithmetic/PrimeDigits.lean
  strict_lean PrimeDigitArithmetic/CheckPrimeDigits.lean
' sh "$tmp"
```

The checker compares the exact theorem type against both Edition copies,
audits the standard axioms, and rejects transitive reuse of either original
proof. The teaching file itself needs only Mathlib.
