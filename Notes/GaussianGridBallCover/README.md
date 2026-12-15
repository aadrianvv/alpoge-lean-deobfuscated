# How many small balls cover a complex sup ball?

On `Fin n → ℂ`, distance is the largest of the coordinate distances. Let
`K ≥ 1`. There is a single number `N ≤ (2K+3)^(2n)` such that, for every
center `y` and every positive radius `t`, the open ball of radius `K*t`
about `y` lies in the union of `N` open balls of radius `t`.

1. **Normalize.** In each coordinate use `u = (z_j-y_j)/t`; a point in the
   large ball has `‖u‖ < K`. Take `M = ceil K`. Both coordinates of the
   nearest Gaussian integer to `u` lie in the integer interval `[-M,M]`.
2. **Round strictly inside the small ball.** The real and imaginary rounding
   errors each have absolute value at most `1/2`. Their squares add to at
   most `1/2`, so the complex error has modulus strictly less than one.
   Taking the largest coordinate error and multiplying by `t` gives
   strict membership in the open ball about the grid center.
3. **Count before embedding.** There are `2M+1` choices for each of the
   `2n` integer coordinates, and `2M+1 < 2K+3`. Enumerate the finite
   product itself with `Finset.equivFin` and send each index to its
   translated, scaled complex center. The archived proof instead counts
   the image grid from above using `card_image_le`.

For example, in one complex dimension with `K = 3/2`, this uses the 25
integer pairs in `[-2,2] × [-2,2]`, within the stated bound of 36. It does
not optimize the cardinality or require the centers to lie inside the large
ball.

## Source and replay

This is a readable proof of the Alpöge–Anonymous–Claude covering argument in
project-04
[`P.M97394:47–135`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97394.lean#L47-L135).
The archive has identical copies in projects 01 and 09. The corresponding
[Reading Edition](../../Edition/P/Hyperbolicity/B/BallCoveringByRescaling.lean)
spans are:

| Role | Archive lines and name | Reading Edition lines |
| --- | --- | --- |
| Rounded integer stays in the box | 47–59, `w903723` | 53–65 |
| One complex coordinate has error less than one | 61–76, `w557174` | 67–82 |
| Uniform covering and cardinality bound | 78–135, `w575774` | 84–141 |

The weighted cutoff proof uses the cover with ratio `2*R` in
[`P.M16648:270`](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16648.lean#L270).
This chapter does not prove that downstream estimate or the separate
Haar-integral rescaling formula at `P.M97394:13–45`.

The replay compares the full covering theorem type with the imported
Reading Edition, checks its axioms and the actual grid inputs in its proof,
and verifies that the rewritten proof does not depend on the source module.

```sh
lake env python3 scripts/check_examples.py Notes/GaussianGridBallCover
```
