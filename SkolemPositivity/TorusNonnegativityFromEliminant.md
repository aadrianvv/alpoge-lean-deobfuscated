# From the eliminant to a nonnegative torus minimum

Write `μ(x)` for the minimum of the real Laurent family on the unit torus.
Compactness gives an actual minimizer; joint continuity makes `μ` continuous.
The archived determinant argument says that this minimum is a root of a
specialized polynomial.

1. Before specialization, divide the leading polynomial by the largest
   power of the **value** variable that divides it. The constant term of the
   reduced polynomial is the eliminant, which only depends on the parameter.
2. After the cutoff the eliminant is nonzero. The leading polynomial
   survives specialization, and the original root identity says that either
   `μ(x) = 0` or the reduced polynomial vanishes at `μ(x)`.
3. Apply [the connected-ray proof](PropagateStableNonnegativity.md).
   The minimum is eventually nonnegative by the eventual hypothesis on
   the whole torus. It is then nonnegative everywhere after the cutoff, and
   the same is true of every point above that minimum.

For instance the model polynomial `y^3 * ((x - 1) + y)` has eliminant
`x - 1`. Removing `y^3` retains the zero alternative but shows why a
nonzero branch cannot reach zero for `x > 1`.

## Archive map


| Project 03 source | Reading |
| --- | --- |
| [P.M15772:25–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L25-L30), [47–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L47-L60), [173–191](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L173-L191) | Compactness, characteristic-polynomial specialization, and Laurent continuity, rebuilt as private supports. |
| [P.M15772:94–163](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L94-L163), `w555994` | Existing determinant-root relation at an actual minimum, reused. |
| [P.M15772:193–275](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15772.lean#L193-L275), `w285871` | `torusNonnegativeAfterEliminantCutoff`, exact original theorem type, using the new P.M82547 connected-ray proof. |

The argument is applied in the effective stable cutoff at
[P.M74638:96–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74638.lean#L96-L101). We do not reprove the
determinant-root relation or the numerical root bound, and we do not
assemble the full positivity result.

## Narrow replay from the repository root

Use the repository's pins with cached Mathlib objects. The prior
`PropagateStableNonnegativity.lean` teaching module must be present.

```sh
lake build +P.Roth.T.TorusMinimumEliminationPolynomial
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemPositivity"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    for source in PropagateStableNonnegativity TorusNonnegativityFromEliminant; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        -o "$dir/SkolemPositivity/$source.olean" "SkolemPositivity/$source.lean"
    done
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemPositivity/CheckTorusNonnegativityFromEliminant.lean
  ' sh "$tmp"
)
