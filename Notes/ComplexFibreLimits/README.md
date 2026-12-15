# Use the separator to identify the limit of complex lifts

[The finite-fibre results in P.M40572](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40572.lean#L8-L70) supply a
separator $u$: among complex points with the same base character, the
value of $u$ singles out the chosen point $z$. Its base-multiple lemma
also supplies a polynomial $N$ whose image is divisible by the element
$h$ that must stay nonzero.

The late step of Alpöge, Anonymous, and Claude’s
[project-04 P.M21594:93–148](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21594.lean#L93-L148)
starts **after** the construction of the lifts $w_m$. The base parameters
$y_m$ converge to the parameters of $z$, the values $w_m(u)$ converge to
$z(u)$, and each $y_m$ is chosen so that $N(y_m)\ne0$. All these facts,
the separation property and the base divisor are hypotheses here.

1. **Find a limit for each coordinate.** For any fixed $x$, specialize
   its monic minimal polynomial to $y_m$. The image $w_m(x)$ is a root.
   The retained [monic root bound](../../Edition/P/Hyperbolicity/M/MonicRootLocationBounds.lean)
   bounds its norm by a continuous function of $y_m$. Thus the values
   eventually lie in a fixed compact ball for that $x$. An ultrafilter
   refining the sequence tail provides a limit for every $x$ along the
   same filter; the ball may depend on $x$.
2. **Identify the pointwise limit.** Continuity of addition and
   multiplication and uniqueness of limits show that the limits define a
   $k$-algebra map. Evaluating every base polynomial is continuous in the
   parameters, so the limit map restricts to the base character of $z$.
   The chosen coordinate $u$ has exactly the value $z(u)$, so the
   separator forces the limit map to equal $z$.
3. **Choose a lift in the principal open.** The finitely many requested
   coordinates are eventually within $\varepsilon$ of their $z$-values.
   Also $w_m(h)$ cannot vanish: that would make $N(y_m)=0$, since
   the image of $N$ is divisible by $h$. Choose one index satisfying
   the finite neighbourhood condition.

This is the closing argument inside `w409602`, not the complete
approximation proof `w547147`. The construction and lifting of nearby
root data in lines 47–90 are not reproved. In particular this chapter
does not replace the integral-extension lifting theorem P.M77686.
The original file has byte-identical copies in projects 01, 02, 04,
and 09.

| Archive lines | Reading step |
| --- | --- |
| 93–118 | A compact ball and a limit for each element |
| 119–135 | The limit is a point in the same fibre and the separator identifies it |
| 136–148 | The simultaneous neighbourhood stays off the zero locus |

The stock checker audits the proof’s dependency on the retained monic root
bound and the two named stages, and verifies standard axioms. The late
cut is not an original named declaration. An exact comparison to the
authenticated late passage uses the separate temporary replay.

```sh
lake env python3 scripts/check_examples.py Notes/ComplexFibreLimits
lake env python3 Notes/ComplexFibreLimits/Replay/verify_archive.py --fetch
```

The optional second command authenticates the original archive member and
generates the comparator outside the checkout. Use `--archive` with the
official part-5 tarball to authenticate the entire archive instead.
