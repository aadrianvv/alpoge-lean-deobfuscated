# Trim a prime block: cross the target, then erase one

Among subsets whose weight sum reaches `T`, choose one of minimum
cardinality. If it is nonempty, erasing any element must lower the sum
below `T` or contradict minimality. The erased weight is at most `L`;
subtracting it leaves sum at least `T-L`. If the chosen subset is empty,
`T = 0` and it already works. The argument does **not** assume all
weights are nonnegative.

The prime application uses weight `log P` and trims each previously
chosen disjoint prime block inside that block, preserving disjointness.
This packet proves only the trimming step, not the disjoint-block
construction, its outer estimates or an arithmetic theorem depending
on them. It is an alternative to both Edition insert/erase inductions,
not an algorithm or a new inequality.

## Exact receipt

- [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html):
  project 06 part 7 and project 13 part 11 copies of
  [P.M58324:45–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P/M58324.lean#L45-L54)
  are byte-identical. Full-file SHA-256
  `35fb71777625d53e99112b5c0cebbfc6d81e108d4e0dd227bd003821154b2bde`
  matches the inventory; exact excerpt SHA-256, with final LF,
  `3c1fabb6cc314a55ecb0adde7d6bd20996e5d35d56fdb07434ed8c05d62c403f`.
  Target `w357961.w075803.w992336.w926859`. Archive closure: **one
  project module**, which imports Mathlib only.
- [P.M58324:79–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P/M58324.lean#L79-L88)
  calls it at lines 84–85 to select prime subblocks. [P.M98904:237–245](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P/M98904.lean#L237-L245)
  uses the resulting disjoint blocks at line 243.
- The [main reversible edition, lines 50–59](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a9efdb3445d6dc6ac8a0c5a06d6db2a06f812dc/Edition/P/Auxiliary/D/DisjointPrimeBlocksWithBoundedLog.lean#L50-L59)
  has blob `8f1ef920ff65a10727ca42eea5ba732a930d5575`. It represents
  the numbered projects in the Edition index. The [zeros/Zilber–Pink
  reversible alternative, lines 59–72](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/1a9efdb3445d6dc6ac8a0c5a06d6db2a06f812dc/Edition/P/Auxiliary/P/PrimeBlocksWithControlledLogProduct.lean#L59-L72)
  has blob `d5045589b2fdd872d920e967bc429ae024228dbd`. It has the same
  theorem name and statement; its archive copy is not byte-identical
  to the numbered-project source and is not used as the provenance
  for the rewrite.

Refreshed main `01c5af8` → `1a9efdb`. REST showed
no open PRs at either observed tip; the intervening changed files do not
touch the passage. Exact source, theorem and prime-block claim
searches did not show an overlap. The project-11 uniform-prime
selection claim #20 concerns P.M00169, P.M44363 and P.M14996, not this
finite trimming step.


## Pinned replay

Run with the repository's pinned Lean 4.34.1 and warm Mathlib objects. The two Edition copies expose the same declaration name, so they are compared in separate Lean processes.

```sh
lake build '+P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog:olean' \
  '+P.Auxiliary.P.PrimeBlocksWithControlledLogProduct:olean'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/PrimeBlockTrimming"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  strict_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  strict_lean -o "$1/PrimeBlockTrimming/PrimeTrim.olean" PrimeBlockTrimming/PrimeTrim.lean
  strict_lean PrimeBlockTrimming/CheckPrimeTrimEdition.lean
  strict_lean PrimeBlockTrimming/CheckPrimeTrimAnalyticEdition.lean
' sh "$tmp"
```

Both comparisons check the underlying type, standard axioms, and proof independence.
