# One denominator for a rational column span

This passage adapts
[project-03 P.M10051, lines 15–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M10051.lean#L15-L150).
An integer matrix has a single nonzero integer multiplier such that every
integral vector in its rational column span admits bounded integer
coefficients after multiplication by that multiplier. The multiplier
depends only on the matrix, not on the vector.

The proof first retains independent columns spanning the image and then
retains independent rows in the resulting matrix. This yields a nonsingular
square minor. Its determinant is the multiplier. Applying its adjugate to
the selected entries of the target recovers the scaled coordinates in the
chosen columns. The span identity then certifies the system on all rows.

For example, the matrix with columns (2, 4) and (6, 12) has (1, 2) in
its rational column span. Keeping the first row and first column gives the
minor [2], so the multiplier is 2. The resulting integer coefficients
(1, 0) produce (2, 4), twice the target.

| Archive declaration and lines | Reading declaration | Teaching declaration |
| --- | --- | --- |
| `w328614`, 15–23 | `minor_det_abs_le_bound` | `determinantOfBoundedMinor` (private) |
| `w951616`, 25–66 | `exists_nonsingular_minor_spanning_columns` | `nonsingularMinorWithSpanningColumns` (private) |
| `w893027`, 68–150 | `scaled_integral_solution_bound` | `clearRationalColumnSpanDenominators` |

The [shared statement](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M82179.lean#L85-L91)
and determinant bound are unchanged. The adjugate bound and extension by
zero are factored from the original final proof. The statement is used
at [P.M55550, lines 39, 44 and 49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55550.lean#L37-L50)
in the reductions to bounded solutions of prime-power equations.

## Replay

From the repository root with its pinned Lean toolchain and Mathlib:

```sh
(
  set -e
  lake build +P.Roth.I.IntegralLinearSystemScaledSolution
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/RationalImage"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/RationalImage/BoundedDenominator.olean" RationalImage/BoundedDenominator.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      RationalImage/CheckBoundedDenominator.lean
  ' sh "$tmp"
)
```

This reaches the original comparison module and its five-module Edition
definition closure plus Mathlib, not the downstream solution-bound
development. The checker compares the values of the shared statement and
determinant bound, and the full types of all three theorems including the
two private theorems. It rejects nonstandard axioms and any transitive
dependency on a declaration from the
[original proof module](../Edition/P/Roth/I/IntegralLinearSystemScaledSolution.lean).

[The pinned standalone check](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49509687765) passed. This denominator step is used together with the [factorial period](../PowerPeriod/README.md) at the repeated recurrence substitutions in [P.M55550, lines 36–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55550.lean#L36-L50). The lift gives an integral vector; the factorial period then makes the necessary exponent reductions preserve congruences. This pair does not reprove the enclosing explicit bound.
