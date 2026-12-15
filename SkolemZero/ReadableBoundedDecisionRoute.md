# Decide whether the recurrence has a zero

The arithmetic inputs give a positive residue period $L$ and a cutoff
$B_0$ after which the **zero predicate** repeats. This is not a
periodicity claim about the values. The first tail window is
$[B_0+1,B_0+L]$. A zero beyond that window has a congruent zero inside it.
Consequently any zero has a witness in the closed interval $[0,B_0+L]$.

[ReadableBoundedDecisionRoute.lean](ReadableBoundedDecisionRoute.lean)
constructs that endpoint $B=B_0+L$ and separately establishes both
properties required by the search:

- The function returning $B$ from the order and input height is computable.
- If a zero exists, there is one at or below $B$.

The [trailing shift](TrailingZeroShift.lean) (P.M49425) enters the proof
of the cutoff. The final decision combines the [padded evaluator](ComputePaddedRecurrenceTerms.lean)
(P.M65092) with the [inclusive finite test](DecideZerosByBoundedSearch.lean)
(P.M29899). Searching through $B$ includes index $B$ and, even if $B=0$,
includes index zero. It does not need to construct all residue progressions.

## Exact scope and source

Original archive, project-03
[P.M85133, lines 47–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L47-L53).
This is archive `w439130.v447140.v804606.w827225 : w743403`, reversible Edition
[`skolem_decision_reduction`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/a9d7a5079a9e0580127c75c8c0161c68c7e1448b/Edition/P/Roth/S/SkolemReductionAssembly.lean#L59-L67),
and teaching `SkolemZeroTeaching.decideSkolemZerosFromArithmeticBounds`.
All three use the exact statement `SkolemDecidableFromAux` after renaming.
The separate zero-description theorem at archive lines 55–60 is not
part of this adaptation.

The arithmetic hypotheses are unchanged: computable exponential-zero
and generator-discriminant bounds. This is not a running-time guarantee.

- Official `Arithmetic_part5of14.tar.gz` SHA-256:
  `4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a`
- Archived `Arithmetic/project-03/src/P/M85133.lean` SHA-256:
  `a99188637ef8dbfac02442f88384fe47208e1901742a6a564686c9c8dad15af8`

## Narrow replay

Use the repository-pinned toolchain and a warm Mathlib cache. The ordinary
Edition comparator builds 33 Edition modules; there is no need to build a
published-statement target. Include the staged P.M29899 teaching file
`SkolemZero/DecideZerosByBoundedSearch.lean` in the same checkout.

```sh
lake build +P.Roth.S.SkolemReductionAssembly
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/SkolemZero"
cp SkolemZero/{TrailingZeroShift,ComputePaddedRecurrenceTerms,DecideZerosByBoundedSearch,ReadableBoundedDecisionRoute,CheckReadableBoundedDecisionRoute}.lean "$work/SkolemZero/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  for m in TrailingZeroShift ComputePaddedRecurrenceTerms DecideZerosByBoundedSearch ReadableBoundedDecisionRoute; do
    lean "${flags[@]}" -o "SkolemZero/$m.olean" "SkolemZero/$m.lean"
  done
  lean "${flags[@]}" SkolemZero/CheckReadableBoundedDecisionRoute.lean
' bash "$work"
