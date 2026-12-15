# How does a root stay nearby when the base parameters move?

Fix a complex point `z` of an integral algebra over the polynomial base
and an algebra element `u`. Write `Q` for the monic minimal polynomial of
`u` over the base. Specializing the coefficients at the base coordinates
of `z` makes `z(u)` a root: evaluate the defining relation for `u`, then
apply `z`.

When the base point moves to `y`, keep the proposed root `z(u)` fixed.
The residual `Q_y(z(u))` is one multivariate polynomial in `y`:
substitute `z(u)` into each term once and keep its coefficients as
polynomials in the base variables. It is continuous, and it vanishes
at the original base point. Given `δ = 1/(m+1)`, the conditions
`dist(y,c) < δ` and `|Q_y(z(u))| < δ^(degree Q)` therefore hold together
in a neighborhood of `c`.

A nonzero base divisor cannot vanish on that whole neighborhood, so
choose `y` satisfying both inequalities and avoiding its zero set.
Specialization preserves the degree because `Q` is monic. If all roots
of `Q_y` were at distance at least `δ` from `z(u)`, their product formula
would contradict the small residual. Thus some root `r` is also within
`δ`. This step has found a base point and a root, not an extension of
`z` or a point of the original integral algebra.

## Sources and replay

[Project 04, P.M21594:47–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21594.lean#L47-L76),
the original Alpöge–Anonymous–Claude proof in the [MIT source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
prepares and proves the local assertion `w424931` (the reversible
[Edition:67–82](../../Edition/P/Hyperbolicity/C/ComplexPointApproximationOffZeroLoci.lean#L67-L82) names it `hApprox`). At line 77 the original proof chooses the
sequences; line 78 begins the separate integral lifting argument.
The same source bytes appear in projects 01, 02, and 09.

The reading proof collects the residual into one polynomial instead
of proving continuity coefficient by coefficient. It retains the
original neighborhood avoidance
([P.M04752:7–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04752.lean#L7-L15))
and nearby-root estimate
([P.M76559:23–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76559.lean#L23-L42))
through their unchanged Edition modules. It does not import the enclosing
P.M21594 proof, build a lift, or prove the later limit argument.

```sh
python3 scripts/check_examples.py Notes/NearbySpecializedRoots --plan
lake env python3 scripts/check_examples.py Notes/NearbySpecializedRoots
lake env python3 Notes/NearbySpecializedRoots/Replay/verify_archive.py --fetch
```

The stock check audits the actual proof inputs and axioms. The last,
optional command authenticates the original source and compares the
extracted statement and binder modes exactly in Lean. The local
assertion has no exported declaration to compare directly. The original
proof is generated only in a temporary directory, using a handwritten
template and the verified source bytes; it is not included here. Pass
`--archive` with MIT `Arithmetic_part5of14.tar.gz` instead of `--fetch` to
authenticate the complete official archive before extracting the member.
