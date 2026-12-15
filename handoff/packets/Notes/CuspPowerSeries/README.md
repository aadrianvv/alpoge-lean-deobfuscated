# Why does a q-expansion proved high in the cusp hold everywhere?

A power series can agree with a function near the cusp without yet being
known to converge everywhere in the upper half-plane. The original theorem
moves to the \(q\)-disk, fills its puncture, and applies the Taylor theorem
on the entire open unit disk.

## One analytic germ determines its coefficients

If the scalar series \(\sum a_n z^n\) converges throughout \(|z|<r\), test
it at each nonnegative real \(s<r\) to show its formal multilinear series has
radius at least \(r\). At \(z=0\) the only term that can contribute is \(a_0\).
The derivative formula is
\[
  \frac{d^n}{dz^n}\left[\sum_k a_k z^k\right]_{z=0}=n!\,a_n.
\]

For uniqueness, suppose two series give the same function on
\(0<|z|<r\). Their **own** sums are analytic at zero, even if the common
function has not been given a value there. Continuity first makes the two
sums agree at zero. They now represent the same analytic germ, so their
formal series and hence their scalar coefficients agree. The Lean proof
compares these two formal series directly rather than differentiating their
difference one order at a time.

## Turn the height cutoff into a disk

Let \(h>0\) be the period, \(q_h(\tau)=\exp(2\pi i\tau/h)\), and let \(Y\)
be the height above which the expansion is supplied. The key correspondence is
\[
  |q_h(\tau)|<\exp(-2\pi\max(Y,0)/h)
    \quad\Longleftrightarrow\quad
  \operatorname{Im}\tau>\max(Y,0).
\]
For each nonzero \(q\) in the small disk, the logarithmic inverse gives a
point \(\tau\) with \(q_h(\tau)=q\). The proof applies this equivalence to
the inverse point directly rather than redoing a signed logarithm estimate.
The use of \(\max(Y,0)\) ensures the inverse point lies in the upper
half-plane even if the supplied height \(Y\) is negative.

Periodicity identifies the original function with its cusp function on this
punctured disk. The cusp value at zero is defined by the punctured limit;
the power sum supplies that limit. Filling this puncture makes the cusp
function analytic at zero, and it is already holomorphic at every other
point of the unit disk by periodicity and the original holomorphy. Its Taylor
coefficients are therefore the supplied \(a_n\), since the factor \(n!\)
cancels the Taylor normalization.

For example, with \(h=1\) and \(Y=1\), data verified on the much smaller
disk \(0<|q|<e^{-2\pi}\) fixes the Taylor series on \(|q|<1\). This is
analytic continuation within the open disk, not a convergence claim on its
boundary.

## Source and replay

| Step | P.M60229 archive | Edition |
| --- | --- | --- |
| Radius of the scalar power series | 17–38, w619955 | 23–44 |
| Derivative at zero | 40–45, w449188 | 46–51 |
| Analyticity at zero | 47–50, w206882 | 53–56 |
| Summability at zero | 52–53, w093386 | 58–59 |
| Uniqueness from the punctured disk | 55–88, w368948 | 61–94 |
| From high-cusp expansion to all of the upper half-plane | 90–161, w455046 | 96–167 |

Project 04, 06, and 07 have the identical archive file; the comparator is
[the shared Edition module](../../Edition/P/Consequences/P/PowerSeriesUniquenessAndQExpansion.lean).
Project 04 P.M22490:409 and :415 use the summability-at-zero and the radius
result to construct an analytic function on the disk. They do not invoke the
last theorem there. There is no Edition proof input in the teaching proof.

The final theorem retains \(h>0\), holomorphy, \(h\)-periodicity, and the
given expansion at **every** upper-half-plane point strictly above the
supplied height. It is not a meromorphic or nonperiodic statement.

From the repository root, replay on the pinned toolchain:

~~~sh
lake env python3 scripts/check_examples.py Notes/CuspPowerSeries
~~~

The checker compares all six complete statements by kernel definitional
equality, then checks their owners, universe parameters, binder modes,
standard axioms, and actual proof dependencies.
