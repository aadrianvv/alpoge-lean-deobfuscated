# The centralizer of a non-scalar 2×2 matrix

If $A$ is a non-scalar $2\times2$ matrix over a field and $M$ commutes
with it, then $M=aI+bA$. The [fixed-point intertwiner argument](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/511ca9061e42943a7538ea9880dfafc77842ef62/Edition/P/AdditionalResults/P/ProportionalWitnessFromIntertwiner.lean#L90-L110)
uses these two coefficients to set up a lattice search modulo a prime
(archive P.M32260, line 97). This draft does not perform that search.

- **One off-diagonal entry is nonzero.** If $A_{01}\ne0$, choose
  $b=M_{01}/A_{01}$ and let $X=M-bA$. Now $X_{01}=0$ and $X$ still
  commutes with $A$. Comparing entry 00 gives $A_{01}X_{10}=0$;
  entry 01 gives $A_{01}X_{00}=A_{01}X_{11}$. Cancelling the pivot
  makes $X$ scalar. If only $A_{10}$ is nonzero, transpose both
  matrices and use the same argument.
- **Both off-diagonal entries are zero.** The non-scalar hypothesis
  makes the two diagonal values distinct. Commutation forces $M$ to
  be diagonal as well. Choose $a,b$ by matching the two diagonal
  values, which is ordinary affine interpolation.

This replaces the two separate fraction-clearing proofs for nonzero
off-diagonal entries with one residual argument.

## Source and replay

Alpöge, Anonymous and Claude, project-04, [archive part 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
This rewrites P.M13680, lines 13–56, archive `Matrix.w807242`,
reversible [`Matrix.eq_add_smul_of_commute_not_scalar`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/511ca9061e42943a7538ea9880dfafc77842ef62/Edition/P/AdditionalResults/C/CentralizerOfNonScalar2x2Matrix.lean#L18-L61),
and teaching `MatrixCentralizerTeaching.eqScalarAddMultipleOfCommute`.
The original type is unchanged. The new private lemmas factor pieces of
the source proof; the archive has no private top-level declarations.

- `Arithmetic_part5of14.tar.gz`: `4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a`
- `Arithmetic/project-04/src/P/M13680.lean`: `248b980d986582e26db5686ba0e547ea1bb23e6fe21e437d32c62dc060787705`

Both hashes matched the repository checksums. The source inventory also
records identical copies in projects 06 and 07.

From the repository root, set `PACKET` to the directory containing the two
Lean files. Use the pinned toolchain and the cached Mathlib imports listed
in the two proofs. The original source has no other Edition dependencies.

```sh
lake build +P.AdditionalResults.C.CentralizerOfNonScalar2x2Matrix
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$PACKET/Centralizer.lean" "$PACKET/CheckCentralizer.lean" "$work/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o Centralizer.olean Centralizer.lean
  lean "${flags[@]}" CheckCentralizer.lean
' bash "$work"
```

The checker compares the full types by `rfl`, requires the three standard
axioms on both sides, and audits the proof and its four private helpers
for Edition dependencies. Local Lean 4.35.0 / Mathlib `56a0058` also
matched the type against the exact original theorem. The pinned replay
does not need the tarball or any downstream module.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49509676362) passed exact comparisons, standard axioms only, and the proof dependency audit.
