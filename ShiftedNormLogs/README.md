# The logarithmic budget in the shifted-norm prime argument

The [shifted-norm reduction](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/43d66ee55c827e44c86c4b5deaee88eea81790be/Edition/P/AdditionalResults/N/NewPrimeDividingShiftedNorms.lean#L95-L112)
uses this inequality to contradict the upper bound obtained if all prime
divisors belonged to the old finite set (archive P.M61744, line 106).
This draft checks only the numerical comparison. It does not prove the
prime-sum or norm estimates that lead to it.

Set $u=N/(2S)$, where $S$ denotes the source's positive scale $S_0$.
Then $\log(N/2)=\log S+\log u$. Cancelling the common contribution
$dN\log S$ and dividing by the positive $2Sd$ reduces the comparison to
$d\log(3N)<u(\log u-6)$.

The cutoff gives $u\ge 500dS$, hence $u\ge500d$ and $u\ge S$. Now
$3N=6Su$, so $\log(3N)\le5+2\log u$. The comparison $500/512$ and
$512=2^9$ gives the numerical lower bound $\log u\ge6.2$. For
$L=\log u$, this makes $5+2L<500(L-6)$ strictly. That is the margin the
cutoff buys: even at $L=6.2$, the right side is $100$ and the left is
$17.4$. Multiplying by $d$ and using $500d\le u$ pays the reduced budget.

## Source and replay

Alpöge, Anonymous and Claude, project-04, [archive part 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
This is the sole declaration in P.M33539, lines 6–52: archive
`w644686`, reversible Edition
[`log_bound_of_large_N`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/43d66ee55c827e44c86c4b5deaee88eea81790be/Edition/P/AdditionalResults/E/ElementaryLogInequalityForLargeN.lean#L11-L57),
and teaching `ShiftedNormLogTeaching.logBudgetAtLargeShift`.
The original type and all constants are unchanged. The version here
makes the reduced budget and the multiplication inequalities explicit.

The official archive and extracted-module SHA-256 checksums were verified:
- `Arithmetic_part5of14.tar.gz`: `4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a`
- `Arithmetic/project-04/src/P/M33539.lean`: `393a59ea381b94a8d8e50aee16842990228068de74febfb015e8fc7505362896`

The inventory records identical copies in projects 06 and 07. The draft
and the Edition source import only `Mathlib.Analysis.Complex.ExponentialBounds`.

From the repository root, set `PACKET` to the directory containing the
two Lean files. Use the pinned toolchain and Mathlib objects. If needed,
fetch the cache for `Mathlib.Analysis.Complex.ExponentialBounds` first.

```sh
lake build +P.AdditionalResults.E.ElementaryLogInequalityForLargeN
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$PACKET/LogBudget.lean" "$PACKET/CheckLogBudget.lean" "$work/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o LogBudget.olean LogBudget.lean
  lean "${flags[@]}" CheckLogBudget.lean
' bash "$work"
```

The checker compares the full types by `rfl`, requires exactly the three
standard axioms on both sides, and rejects any teaching dependency on the
Edition source. Local Lean 4.35.0 / Mathlib `56a0058` also checked the type
against the original archived theorem. No archive or downstream checkout is
needed for the pinned replay.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507602603) passed exact comparisons, standard axioms only, and the proof dependency audit.
