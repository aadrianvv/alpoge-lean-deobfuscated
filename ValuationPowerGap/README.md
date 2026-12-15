# Why exponent eight is exceptional in the valuation calculation

Let a nonzero multiplicative valuation value be `WithZero.exp a`, with
integer index $a$. A value at most one has $a\le0$; taking an $n$th power
changes its index to $na$. This `exp` and its inverse are changes of
notation between additive and multiplicative integers, not real functions.

For $n\ge7$, either $a=0$ and the power has value one, or $a\le-1$ and
the power has index at most $-7$. If its index is exactly $-8$, the
case $a\le-2$ is impossible because then $na\le-14$. Thus $a=-1$ and
$n=8$. In usual valuation notation, where these indices are negated,
the gap excludes orders 1 through 6, and order 8 forces exponent 8.

The [twisted-power reduction](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c46aca53af1b65a29ed7dd959f758412b991f09e/Edition/P/Arithmetic/T/TwistedPowerFinitenessReduction.lean#L19-L29)
uses this after cancelling coefficients of valuation one in a ratio
(archived P.M06116, lines 13–23, call at line 22). This explains the
local use of the $N\ne8$ hypothesis, not a result about the global
height estimate at $N=8$.

## Exact scope and source

Alpöge, Anonymous and Claude, project-12, [archive part 11](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
This packet rewrites one theorem only: P.M70134, lines 12–34, archive
`w439130.w559789.Field.w058713.w413764`, reversible Edition
[`discrete_power_gap_and_exp_neg_eight`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/c46aca53af1b65a29ed7dd959f758412b991f09e/Edition/P/Arithmetic/N/NumberFieldPowerValuationReduction.lean#L17-L39)
in `P.Arithmetic.N.NumberFieldPowerValuationReduction`. Its full type is unchanged;
the proof makes the multiplication bounds explicit instead of relying
on nonlinear arithmetic automation. The rest of P.M70134 is not translated.

The official archive checksum and the inventory checksum for the extracted
module were verified:

- `Arithmetic_part11of14.tar.gz`: `d2cef27a4339fd50c92153af5da89cd0a80a2a4b7ee61324eca3b7dd3fbc1d62`
- `Arithmetic/project-12/src/P/M70134.lean`: `f3d194b9be162f665f40fb326f8c0aefc881dbac882b28388131bcb9d9f38db3`

## Narrow pinned replay

From the repository root, set `PACKET` to the directory containing the
two Lean files. The teaching module imports only
`Mathlib.Algebra.Order.GroupWithZero.Canonical` and
`Mathlib.Algebra.Order.Ring.Int`. The Edition comparison uses the older
source's 22-module Edition closure, which has a pre-existing `import Mathlib`
at its base. Use cached Mathlib objects; the checker does not use a tarball.

```sh
lake build +P.Arithmetic.N.NumberFieldPowerValuationReduction
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$PACKET/DiscretePowerGap.lean" "$PACKET/CheckDiscretePowerGap.lean" "$work/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o DiscretePowerGap.olean DiscretePowerGap.lean
  lean "${flags[@]}" CheckDiscretePowerGap.lean
' bash "$work"
```

The checker compares the full types by `rfl`, requires exactly `propext`,
`Classical.choice`, and `Quot.sound` on both sides, and rejects a proof
dependency on the original Edition module. The standalone proof and the
verbatim closed theorem blocks from both the archive and Edition passed
local Lean 4.35.0 / Mathlib `56a0058` checks. That smoke test did not build
the full source module.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49505473222) passed the exact type, standard-axiom and proof-dependency checks.
