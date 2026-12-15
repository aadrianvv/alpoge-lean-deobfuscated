# Why the segment error is a difference of squares

The [single exchange](ProjectiveExchange.md) uses two equalities for
the interpolation of a pair of consecutive levels. Here we trace them
back to a geometric decomposition and prove the underlying integrals.
We also prove how a common base cancels when interpolation is
transported to an auxiliary cone. The transport and the description of the
residual interpolant by a finite family of profiles remain inputs.

## The scalar computation

Write $a=l(1-\eta/4)$, $b=l(1+\eta/2)$, $L=\log(b/a)$, $W=(a,b)$
and $\chi=1_W$. Assume $l>0$, $0<\eta<1/4$ and $W\subseteq[1,p)$.
The [inclusion](WindowMoments.lean#L37-L43) follows in particular
from the archived bounds $l\ge2$ and $2l\le p$. On $[1,p)$ use
[the measure](WindowMoments.lean#L24-L32) $d\nu=d\mu/\mu$ from
P.M13756 lines 21–22. Integration over the window gives

$$
\int\chi\,d\nu=L,\qquad
\int\mu\chi\,d\nu=b-a,\qquad
\int\mu^2\chi\,d\nu=(b^2-a^2)/2.
$$

[The proof](WindowMoments.lean#L45-L88) changes the density and
integrates the reciprocal, the constant function and the identity.
This follows P.M68397 lines 44–72. Hence the [energy of an affine
profile](WindowMoments.lean#L114-L139) is

$$
\int ((A+B\mu)\chi)^2\,d\nu
  = A^2L+2AB(b-a)+B^2(b^2-a^2)/2.
$$

This proves the scalar calculation inside P.M83176 lines 36–52. Using it for a distance also requires the profile isometry along a nonzero direction, validity of both profiles and identification of the measure with $\nu$.
For integrability it suffices that the window is bounded and that
$1/\mu\le1$ on the support of the measure.

## What the geometric input says

Let $k$ be the number of nodes and $0\le\alpha\le1$. The incoming
profile is $\gamma=a\alpha\chi$. The [two-coordinate
model](ProfilePlane.lean#L25-L43) has a point $F(u,v)$ for each pair
of profiles, with $F(0,0)=0$. For measurable profiles bounded on
$[1,p)$ it assumes that squared distances equal the sum of the two
squared $L^2(\nu)$ distances. This combines the two distance laws in
P.M08575 lines 106–112 and 117–122. We can derive this metric law
from the two pairing identities below.

For the input $x$ and interpolated value $h$ at a fixed point,
[HasProfileSplit](ProfilePlane.lean#L45-L58) assumes a common base
contribution $D_0$ and an auxiliary point $z$ satisfying

$$
\|x\|^2=D_0+\|F(\gamma,0)\|^2,\quad
\|h\|^2=k^2D_0+\|z\|^2,\quad
d(h,kx)=d(z,F(k\gamma,0)).
$$

These are the roles of P.M52519 lines 121–141. The archive gives
$D_0=2a^2jL$, but its value cancels. At each active frequency suppose
$2\mu\le k\gamma(\mu)$ and $\gamma(\mu)\le\mu$. Under those conditions
we also assume that $z$ has the [two outgoing profiles](ProfileSplit.lean#L54-L73)
of P.M68397 lines 159–175 and P.M47456 lines 87–91. They equal
$k\gamma(\mu)-\mu$ and $\mu$ on the active set and vanish off it.

## Why the calculation works

The [threshold](ProfileSplit.lean#L75-L102) $2e^L\le k\alpha$
ensures $2\mu\le 2b=2ae^L\le ka\alpha$ on $W$, while
$a\alpha\le a<\mu$. Thus $z=F((ka\alpha-\mu)\chi,\mu\chi)$.
Subtracting the scaled input in the two scalar coordinates gives
$(-\mu\chi,\mu\chi)$. The two equal energies each contribute
$(b^2-a^2)/2$. For the norm calculation, the first coordinate also
contributes the cross term $-2ka\alpha(b-a)$. Together these give
[the two equalities](ProfilePlane.lean#L60-L91)

$$
d(h,kx)^2=b^2-a^2,\qquad
\|h\|^2=k^2\|x\|^2-2ka\alpha(b-a)+(b^2-a^2).
$$

This is the calculation of P.M47456 lines 93–126. Its third conclusion,
a separate inequality for nearby segment parameters, is unused.
[SegmentGeometry](ProfilePlane.lean#L100-L117) asks for this split on
the actual data at each point. The archive moves to those data by
equivariance and reduction of the modulus in P.M69044 lines 52–74
and P.M26719 lines 139–149. That transport remains part of the input.

## Bringing back the supplied operators

The archive's [two requirements](ExternalLevels.lean#L43-L49)
couple the supplied family to our operators. They are $G_0=0$ and agreement of $G_{j+1}$ with single-row unit spikes on
uniform inputs. See P.M26719 line 23 and P.M99009 lines 104–106.
[Homogeneity at zero](ExternalLevels.lean#L51-L83) proves agreement at
index zero too. The two transformed rows are uniform separately, so
[the external pair identity](ExternalLevels.lean#L85-L94) and
[transfer of the segment laws](ExternalLevels.lean#L103-L115) use
agreement only where it is available.

The [resulting single exchange](ExternalLevels.lean#L117-L129) is
conditional on the supplied family and its geometric split, the
projective and level-system laws, the coordinate experiment and the
agreement of the fibre operations. Constructing those inputs remains
open in this reading.

## Why the energies add

For a fixed nonzero direction, let $D(u)$ denote its point at profile
$u$. [The pairing law](ProfileDirections.lean#L49-L55) is
$\langle D(u),D(v)\rangle=\int uv\,d\nu$ for measurable profiles bounded on
$[1,p)$. For two independent directions the second input is
$\langle D(u),E(v)\rangle=0$ for every such pair. These correspond to
P.M13756 lines 156–161, with the measure fixed as above.

* [Polarization](ProfileDirections.lean#L61-L75) gives the squared
  distance integral within a direction. Linearity of the integral then
  [identifies scaling and addition](ProfileDirections.lean#L79-L113).
  The archive has these operations separately in P.M13756 lines
  137–139 and 150–152.
* Adding a fixed point to both endpoints can shrink a distance in a
  metric cone. [Equality](Lifts/BoxTranslation.lean#L39-L51) holds
  if pairing with this point is additive on the endpoints. This makes
  the CAT(0) midpoint inequality sharp. The [flat triangle
  argument](Lifts/FlatTriangle.lean#L78-L129) then computes the distance
  between the midpoints on the two other sides. See P.M67763 lines
  22–30 and P.M16536 lines 39–83.
* The two directions are closed under box sums and have zero cross
  pairings. For the four points obtained from $u,u'$ and $v,v'$, both
  diagonals have squared length at most the sum of the two squared
  side lengths. Because translations along an orthogonal direction
  preserve distances, the sides and the line joining their midpoints
  satisfy [the reverse bound on the sum of both diagonals](Lifts/OrthogonalCones.lean#L62-L85).
  Thus [each diagonal attains the bound](Lifts/OrthogonalCones.lean#L123-L136).
  This is P.M39748 lines 39–53 and 82–93.

Consequently $F(u,v)=D(u)\boxplus E(v)$ [supplies the required
plane](ProfileDirections.lean#L115-L127). The existence of directions
with these pairing laws remains a geometric input.

## Moving a common base out of interpolation

Write $I(z)$ for interpolation at a fixed point, with labels $z_i$ at
a finite set of nodes. Write $\boxplus$ for the doubled midpoint.
A pair $n,n'$ is opposite if $n\boxplus n'=0$. Suppose that each
label satisfies
$\langle z_i,n\rangle+\langle z_i,n'\rangle=0$.
The archived filtration condition has exactly this meaning for
opposite pairs by P.M44585 lines 38–40 and P.M17602 lines 45–47.

Testing $I(z)$ against the two signs gives lower bounds by the sums
of the corresponding input pairings. Those sums add to zero, and the
two output pairings add to at most zero. Both [lower bounds are
equalities](InterpolationShift.lean#L31-L49). This also proves
the cancellation condition at the output.

Now let $w_i=z_i\boxplus a_i n$ with $a_i\ge0$, $A=\sum_i a_i$,
$x=I(z)$ and $y=I(w)$. Then

$$
\langle y,n\rangle=\langle x,n\rangle+A\|n\|^2.
$$

[Testing the shifted section](InterpolationShift.lean#L51-L71) at
the original optimizer gives the first inequality below. Translation
by $a_i n'$ [undoes](Lifts/OppositePoints.lean#L85-L96) each input
shift, so we can reverse the test to obtain the second.

$$
\langle x,y\rangle\ge\|x\|^2+A\langle x,n\rangle,\qquad
\langle x,y\rangle\ge\|y\|^2-A\langle y,n\rangle.
$$

Adding gives $d(x,y)^2\le A^2\|n\|^2$. Superadditivity gives
$\langle y,x\boxplus A n\rangle\ge\langle y,x\rangle+A\langle y,n\rangle$.
Expanding the square, we obtain
$d(y,x\boxplus A n)^2\le d(x,y)^2-A^2\|n\|^2\le0$.
Thus [the shift passes through interpolation](InterpolationShift.lean#L73-L109)
with the sum of its coefficients. This argument uses only the stated
interpolation laws. P.M23016 lines 35–63 proves the shift by integral
approximation and passage to a limit.

For the [two base directions](ProfileBase.lean#L28-L36), apply the
shift by $v$ first. The condition on $v$ preserves cancellation for
the pair $u,u'$, so the shift by $u$ is valid next. Both shifts
[preserve distance](ProfileBase.lean#L49-L70), and [interpolation
multiplies a common shift by the number of nodes](ProfileBase.lean#L98-L112).
These are P.M08575 lines 43–82.

[Removing the base](ProfileBase.lean#L119-L158) still needs the local
map $\varphi$ of P.M52519 lines 71–86, 112–141. It must preserve
the two relevant norms, scaling and the distance in question, and
carry the input and interpolation to the indicated auxiliary data.
The labels must pair to zero individually with $u$ and $v$, in
addition to cancellation for both opposite pairs. These facts give
the two squared-norm formulas with
$D_0=\|\theta(u\boxplus v)\|^2$ and the distance formula above.
No explicit value of $D_0$ is required. The residual interpolant
still has to equal the two outgoing profiles under the stated
threshold, as in P.M68397 lines 159–175.

## Reading the residual response one frequency at a time

Fix $k$ nodes, an evaluation direction $s$, and a second independent
direction $t$. For a frequency $\mu\in[1,p)$, normalize the input to
$\omega=\gamma(\mu)/\mu$. The polynomial extremal problem assigns a
nonnegative gain $\delta(\omega)$ and a map $\varphi_\omega$ of
directions. [ScalarResponse](ProfileResponse.lean#L77-L90) records
four laws from P.M34018 lines 58–87 and P.M06269 lines 20–27.
The final section derives them from the polynomial problem.
The first three control the gain, its variation, and what happens when
the selected direction changes. The fourth evaluates the extremal
problem when $2\le k\omega$ and $\omega\le1$.

The common part and the extra part in direction $u$ are respectively

$$
a(\mu)=\mu\,\frac{k\omega-\delta(\omega)}2,\qquad
b_u(\mu)=\mu\,\delta(\omega)\,1_{\varphi_\omega(s)=u}.
$$

The [Lipschitz estimates](ProfileResponse.lean#L104-L136) control
these profiles even where the selected direction changes. In that
case either one gain is zero or the sum of the gains is at most
$k|\omega-\omega'|$. This controls the jump in any one coordinate.
[Rescaling](ProfileResponse.lean#L48-L73) preserves measurability
and boundedness on the support. See P.M82173 lines 13–52 and 61–96.

At an active frequency the fourth law gives
$\delta(\omega)=k\omega-2$. If this number is positive then
$\varphi_\omega$ is the identity. If it is zero every extra term
vanishes, irrespective of the map. Thus
[the scalar calculation](ProfileResponse.lean#L137-L168) gives
$a(\mu)=\mu$, $a(\mu)+b_s(\mu)=k\gamma(\mu)-\mu$ and $b_u(\mu)=0$
for $u\ne s$. All components vanish when $\gamma(\mu)=0$.

The remaining geometric input is the [response field
representation](ProfileField.lean#L71-L79) from P.M98009 lines
143–145, with the common term written in the chosen directions
as in P.M47207 lines 93–100. Write $D_u$ for the point map in
direction $u$. The representation gives the residual interpolant as

$$
(D_s(a)\boxplus D_t(a))\boxplus
\mathop{\boxplus}_u D_u(b_u).
$$

Here the last sum is the ordered fold of P.M28661 line 28.
Profiles [agreeing on the support](ProfileField.lean#L27-L42)
give the same point. Only one extra term can survive, so [the
fold reduces to it](ProfileField.lean#L46-L65) without any global
associativity assumption. The orthogonal product law then
[combines the two contributions](ProfileField.lean#L81-L112) on
the $s$ axis. This proves the required residual formula of P.M68397
lines 159–175 under the stated representation and scalar laws.

## A route through single indicators

[The centered argument](IndicatorShift.lean#L52-L103) reaches the same
two-profile conclusion without assuming a representation for arbitrary
profiles. It still needs geometry on a single measurable slice $I$.
Write $\chi(\mu)=\max(\mu,0)\mathbf1_I(\mu)$ and $P_v=D_v(\chi)$.
Distinct directions must give orthogonal profile cones. The
[common-axis input](IndicatorFrame.lean#L28-L42) says that $P_v\boxplus P_w$
is the same point $V$ for $v\ne w$, and supplies an opposite $V'$.
The pairings of each profile point against $V$ and $V'$ must sum to
zero, as in P.M47207 lines 76–101.

[The dual construction](DualSlice.lean#L25-L39) gives another way
to supply this frame. Write $H_v$ for the hyperplane point. Across
different indices, $P_v$ and $H_w$ are opposite. At matching indices
they pair to zero. It is enough to have the axis and its inverse
decomposed using one companion for each index, as in P.M37070
lines 293–302. Cancellation gives [both translations](DualSlice.lean#L84-L110)
of the midpoint $\tfrac12(P_v\boxplus H_v)$. Distinct midpoints
are opposite, so their sum disappears when two translated points are
added. Thus [every pair gives the same axis](DualSlice.lean#L129-L153).
The translated center below is exactly this midpoint.

Set $L_v=P_v\boxplus\tfrac12V'$. Translation along this pair is
reversible. Thus $P_v=L_v\boxplus\tfrac12V$, and distinct $L_v,L_w$
[are opposite](IndicatorFrame.lean#L59-L78). If $\beta$ vanishes on $I$,
$D_v(\beta)$ pairs to zero with every $P_w$. To see that it also
[pairs to zero with $V$](IndicatorFrame.lean#L80-L105), decompose $V$
using $v$ and a second direction, then apply the orthogonal product
formula in those two cones. This avoids assuming that the pairing
distributes over arbitrary box sums. Cancellation gives the same
vanishing against $V'$ and hence every $L_w$.

Two geometric inputs [remain explicit](IndicatorShift.lean#L31-L50).
Interpolation on $0,1,\infty$ must recover the centered family.
On the chosen $k$ nodes, adding $\omega L_v$ to background data
orthogonal to all $L_w$ must add the selected gain times the selected
centered point to the output. These specialize P.M47207 lines 152–164
and P.M35418 lines 46–51. They concern interpolation in the cone.
The scalar score alone supplies neither input.

Each node also contributes $\omega V/2$. The [shift law](InterpolationShift.lean#L73-L81)
brings their sum outside the interpolation. With gain $g$, return
$gV/2$ to the selected point. The common coefficient is now
$(k\omega-g)/2=1$ in the active range. The selected point is $P_s$
whenever $g>0$. Thus a new slice adds $(1+g)\chi$ to the first
profile and $\chi$ to the second, exactly [the indicator step](IndicatorInterpolation.lean#L41-L86)
for the desired split.

For a general profile on $[1,p)$, [round the nonzero ratios up](ActiveApproximation.lean#L56-L110)
to multiples of $\delta$ capped at one. This variant of P.M98009
lines 78–140 keeps each ratio in the active range and preserves its
support. There are only finitely many distinct ratios. Add their
disjoint slices successively. The input changes by at most $p\delta$,
the first output profile by at most $kp\delta$, and the second stays
unchanged on the support of the measure. [Continuity at the nodes](InterpolationContinuity.lean#L43-L65)
and the [squared-integral estimate](ProfileContinuity.lean#L27-L53)
let us pass to the limit. This recovers the active conclusion of
P.M68397 lines 159–175 under the stated geometric hypotheses.

## Passing from approximating families to a centered one

The [transfer law](InterpolationTransfer.lean#L33-L51) allows a
different weight at each prime-field node. Adding the family of
directions $L$ with weights $\omega$ to a compatible background adds
a single direction at the output, with coefficient given by the
limiting polynomial score. The other part of the law says that
pairings of a background with any two distinct directions cancel.

Suppose the law holds for $L'$ and all of its prime-field directions
are within $\varepsilon$ of those of $L$. At node $v$, changing the
direction moves the input by at most $\omega(v)\varepsilon$.
The sharp interpolation bound sums these errors. Changing the selected
output direction costs at most $g\varepsilon$, where $g$ is the gain.
Thus the [total error](InterpolationTransfer.lean#L53-L88) is bounded
by $(\sum_{v\in N}\omega(v)+g)\varepsilon$. The cancellation
error is at most $2\|y\|\varepsilon$ for background $y$. Both bounds
give exact identities if available for every positive $\varepsilon$.

The [Frobenius step](InterpolationTransfer.lean#L120-L147) rescales
the family by $p^{-j}$ by rescaling the weights. A change of the
selected map at zero gain has no effect. P.M35418 lines 19–36 use
[approximants](CenteredLimit.lean#L30-L44) with errors bounded by
$3\sqrt{\operatorname{val}(\top)}/(2p^j)$. The archive then passes
through a larger lattice. An embedding preserving value, top and
meets induces an isometry of the filtration cones. If interpolation
commutes with this map, [the error estimate descends](InterpolationTransfer.lean#L90-L114).
The extension may vary with $\varepsilon$.

For the [specialization to a common weight](CenteredLimit.lean#L66-L100),
the background must cancel on every step against the three pairs
from $0,1,\infty$. For opposite directions this follows from
cancellation of their two pairings, so vanishing of each pairing
suffices. The remaining geometric inputs are the approximating families
with their finite interpolation laws, their compatible backgrounds,
and the extensions and commutation law used to remove the atomless
hypothesis. P.M35418 lines 38–51 make the latter reduction for total
value one.

The factor three in the approximation bound has a concrete source.
At a reference node, the approximant samples the original filtration
at $\lceil a-1/2\rceil/Q$ with $Q=p^j$. After rescaling, each level
moves by at most $1/(2Q)$. Comparing the two filtrations by translations
gives [distance at most $\sqrt{\operatorname{val}(\top)}/(2Q)$](TripleApproximation.lean#L28-L45).
For three nodes at weight one, the active gain is $3-2=1$ and the
selected map is the identity. Taking background zero thus [recovers
the entire approximating family](TripleApproximation.lean#L51-L67)
from those nodes. The original family has the same recovery property
by hypothesis. Applying the sharp distance bound on the three inputs
[adds their errors](TripleApproximation.lean#L69-L93), exactly as in
P.M93192 lines 109–128. Constructing the flags that provide the sampled
steps in P.M93192 lines 39–68 remains a geometric input.

## Recovering the formula from small quotients

In P.M34042 lines 33–77 the directions may be unbounded. The
[limit argument](LocalEstimate/QuotientTransfer.lean#L100-L127) needs the
formula for the projected inputs on a sequence of quotients by $O_n$
with $\operatorname{val}(O_n)\to0$. The ambient filtrations do not have
to converge to one another. The quantities being compared are real
distances, even though their underlying spaces vary with $n$.

Write $q_O$ for restriction to the interval $[O,\top]$, taking each
step $S$ to $S\vee O$, and $J_O$ for interpolation there. The
[order input](LocalEstimate/QuotientInterpolation.lean#L97-L103) is
$q_O(Jz)\le J_O(q_Oz)$ at every level. To see how close these are,
suppose the input levels are bounded by $R\ge0$ and $k$ nodes occur.
Order preservation and [interpolation of constants](LocalEstimate/QuotientInterpolation.lean#L60-L85)
give a bound $kR$ on the output levels. Their squared distance is at
most $2kR$ times their first moment gap. [First moments add](LocalEstimate/QuotientInterpolation.lean#L38-L45),
and projection subtracts exactly the pairing with the indicator of $O$.
By Cauchy–Schwarz that pairing has absolute value at most
$\sqrt{\operatorname{val}(O)}$ times the norm of its other argument.
This gives the [explicit estimate](LocalEstimate/QuotientInterpolation.lean#L105-L130)
from P.M34577 lines 77–96,

$$
d(q_O(Jz),J_O(q_Oz))^2
\le 4kR\left(\sum_v\|z_v\|\right)\sqrt{\operatorname{val}(O)}.
$$

For unbounded data, [truncate first](LocalEstimate/QuotientInterpolation.lean#L143-L176)
so the sum of the tails is below $\varepsilon/4$. Each route through
the diagram incurs this cost once, by the four-point estimate and
contraction of $q_O$. Choosing $O$ small enough makes the bounded
comparison cost at most $\varepsilon/2$. This is P.M83911 lines 27–48.

Now take the interpolation formula in a quotient. Count five errors
when comparing the original two sides.

1. Restriction can [decrease their distance](LocalEstimate/QuotientMetric.lean#L108-L130).
2. Interpolation of the total input need only commute approximately with restriction.
3. At each node, restriction can [change the doubled midpoint](LocalEstimate/QuotientTransfer.lean#L42-L52).
4. The background interpolation introduces a second commutation error.
5. There is one more doubled midpoint at the output.

All five tend to zero. The [resulting transfer law](LocalEstimate/QuotientTransfer.lean#L131-L157)
also recovers cancellation by polarizing the limiting distances. It
assumes order and probe estimates on the original and quotient
operators, one-sided compatibility, and transfer on the projected
families for arbitrarily small $O$. The archive obtains those
families by constructing bounded models in P.M34042 lines 18–23
and 38–47. Their construction remains separate. Here the operator
on a quotient acts directly on the interval of lattice elements.

## Why the critical weight is enough

There is a second route to the active split. It uses the same
common-axis data and three-node normalization. For $k\ge3$, the
[remaining centered identity](CriticalProfile.lean#L29-L33) is just
vanishing at weight $2/k$, with zero background. The [specialization](CriticalProfile.lean#L112-L135)
of the centered formula takes the constant weight $2/k$. For $k\ge2$
the active law of P.M06269 lines 20–27 gives zero gain. Thus the
selected direction drops out and the zero background interpolates
to zero. Supplying the formula itself still requires the geometric
construction. P.M35418 lines 15–20 and 37–51 work over an algebraically
closed field of characteristic $p$, with total mass one for the last
approximation. The proof below uses two
additional inputs, the probe difference inequality from P.M77331
lines 33–35 and the opposite-point case of the two-node formula
from P.M12300 lines 76–79. The following argument is an alternative
derivation of P.M68397 lines 159–175 for this model.

First treat profiles assembled from finitely many disjoint slices.
Write $\chi$ for the identity function on the support of $\gamma$
and zero elsewhere. Put $g=k\gamma-2\chi$. Let $z$ be the interpolated
point at $s$ and $V=D_s(\chi)\boxplus D_t(\chi)$. The claimed point
is $V\boxplus x$, where $x=D_s(g)$.

* Compare $\gamma$ to $(2/k)\chi$. By the [shift law at the threshold](CriticalProfile.lean#L35-L52)
  the latter interpolates to $V$. At each node the distance between
  the two inputs equals $\|x\|/k$. The [sharp interpolation estimate](SharpProbe.lean#L24-L53)
  comes from subtracting the two supporting inequalities and using
  the probe difference bound. It gives $\operatorname{dist}(z,V)\le\|x\|$.
* For one slice $\chi_i$ of weight $\omega_i$, let $P=D_s(\chi_i)$.
  The [three-node section](SliceProbe.lean#L32-L69) for this slice has
  squared norm $\|P\|^2/2$. At a node of the triple remove the other
  two opposite inputs, whose interpolant vanishes. Away from the
  triple use the off-node inequality. Either way the probe attains
  its norm bound there. The probe distance bound then controls
  scaling down to $\omega_i\le1$. The remaining slices pair to
  zero with the centered points. [Testing](SliceProbe.lean#L71-L118)
  and returning the common component gives
  $\langle z,P\rangle\ge(k\omega_i-1)\|P\|^2$.
* Multiply these inequalities by $k\omega_i-2$ and [combine them](ActiveTests.lean#L73-L131).
  The lower bound becomes $\langle z,x\rangle\ge\langle V\boxplus x,x\rangle$.
  The pairing with a box sum is at least the sum of the pairings,
  which is the required direction. Expanding squared distances now
  gives $\operatorname{dist}(z,V\boxplus x)^2\le0$, [identifying the point](CriticalProfile.lean#L74-L109).

[The conclusion](ThresholdSplit.lean#L44-L101) passes to arbitrary active
profiles using the same rounding argument. For $k<2$ the active condition
forces the profile to vanish on the support. For $k=2$ the pair
formula already gives the required vanishing.

To feed this result into the pair estimate, add back the two common
directions with [the base calculation](ProfileBase.lean#L125-L158).
The [transport step](ThresholdBase.lean#L26-L35) uses just two
norms and one distance. They determine the polar pairing, hence
the distance from the output to $k$ times the input. The [combined
statement](ThresholdBase.lean#L44-L70) supplies the profile model
used for the first two conclusions of P.M47456 lines 93–99. Constructing
the auxiliary data and matching those three metric quantities in
the original cone are separate geometric requirements.

## How finite sections give the two estimates

The preceding argument uses a four-point estimate for probes and the
two-node formula for opposite inputs. Each can be reduced to a statement
about finite stages.

At length $q$, take $q$ shifted copies of a fibre input and the
$q$-coordinate filtration of a section. The first operation multiplies
distance by $\sqrt q$ (P.M17947 lines 74–76). For the second, squared
norms are at most $q$ times their original values and pairings are at
least $q$ times their original values. Polarization bounds its distance
factor by $\sqrt q$ too. In the [four-point inequality](FourPointLimit.lean#L58-L91)
for the cone pairing these factors give $q$. Divide by $q$ and take
the limit of differences of pairings, then cancel the common positive
stage scale. See P.M74142 lines 31–35, P.M74262 lines 34–44 and
66–74, and P.M67200 lines 83–91 and 117–122. The result extends to
[arbitrary pairs of sections](FourPointLimit.lean#L30-L56) by approximating
both sections at the same stage. The representation maps, bounds,
convergence, joint density and continuity estimate in the section
variable are inputs here.

For two nodes, let $x_0,x_1$ be integer-step filtrations and $y$ the
output of the finite construction. The product test says that the
intersection of the two input steps is contained in the output step
at the sum of their levels. It suffices to have this at offsets
$R_i-j_i$, with $j_i$ natural. [Round each level up](PairLimit.lean#L28-L55)
to the next integer. The input steps do not change and the output step
can only decrease. A level above the cutoff makes the intersection
bottom. This is the reduction in P.M88110 lines 69–98.

The step inclusions put $x_0\boxplus x_1$ below $y$. The first moment
of $y$ is bounded above by the sum of the input first moments. Since
the first moment increases strictly under strict order, [the two
filtrations agree](PairLimit.lean#L57-L72). The archive obtains the
moment identity from Hermite dimension counting in P.M07097 lines
46–55. The [limit argument](PairLimit.lean#L74-L93) uses the same
scale for the two inputs and the output. Continuity of $\boxplus$
gives the full [two-node formula](PairLimit.lean#L95-L125), hence
vanishing for opposite inputs. See P.M67548 lines 84–87 and P.M12300
lines 76–79. The finite product test, first moment bound and existence
of convergent stages remain explicit assumptions of this reduction.

For the actual [approximation sequence](PairApproximation.lean#L28-L75)
of P.M02811, take $q>1$, multiply each input by $q^f$, truncate at
$fq^f$, round to integer levels and divide by $q^f$. The distance
to the original input is at most the distance to its truncation at
$f$ plus $\sqrt{\operatorname{val}(\top)}/q^f$. Both terms tend to
zero. The [two-node outputs](PairApproximation.lean#L80-L109) therefore
converge too, as soon as the integer product and moment bounds hold
and the interpolant is defined by the limit of those stages.

The [finite first moment](IntegralMoment.lean#L23-L81) comes from
integrating one step per unit interval. With radius $R$ there are
$R$ nonpositive intervals contributing the subtraction of
$\operatorname{val}(\top)$. If $d_j$ denotes the dimension of the
space of sections at length $j$, the step at level $R-j$ contributes
$d_{j+1}-d_j$. The [sum telescopes](IntegralMoment.lean#L83-L101)
to $d_{2R}$ since $d_0=0$. The Hermite count at that length adds
the first moments of the inputs plus the same correction, because
their radii sum to $R$. This proves the moment equality from the
dimension increments and count of P.M07097 lines 46–55.

## The polynomial calculation behind the active range

On the projective line over $\mathbf F_p$, write a quotient as $g/f$
using a coprime pair of polynomials. Its degree $D$ is the larger of
their degrees. At a finite node $v$, take the order $r$ of $g-vf$ at
$v$. At infinity, take $D-\deg f$. The [local score](ProjectiveScore.lean#L27-L49)
at integer weight $a$ is $\min(a,2r-a)$, with full score $a$ for an
identically zero equation. Sum the local scores over the $k$ nodes
and subtract $2D$. See P.M64412 lines 14–28.

Consider two pairs $(f,g)$ and $(f',g')$ with nonzero determinant
$H=fg'-f'g$. At a finite node use $H=f(g'-vf')-f'(g-vf)$.
Both local equations cannot vanish to order higher than the order
of $H$. The same argument at infinity uses the degree deficits.
One of the two local scores is therefore at most $2r_H-a$, where
$r_H$ is the order of $H$ in ambient degree $D+D'$, and the other
is at most $a$. [Summing](ScoreSeparation.lean#L25-L93) and using
[the degree bound](ProjectiveScoreBounds.lean#L48-L68) gives

$$
\operatorname{score}(f,g)+\operatorname{score}(f',g')\le0.
$$

A zero determinant between coprime pairs means they differ by
a nonzero constant and [give the same map](ScoreSeparation.lean#L95-L123).
This recovers P.M60514 lines 39–49 by a different argument. The
archive first constructs a basis satisfying order constraints.
The direct inequality holds for arbitrary weights and pairs with
nonzero determinant. For a fixed pair, [changing the weights](ScoreSeparation.lean#L125-L138)
changes the score by at most the sum of the absolute changes.

Set $q=p^e$ and $a_e=2\lfloor q\omega/2\rfloor$. The pair
$(1,X^q)$ [induces the identity map](FrobeniusScore.lean#L30-L57).
Indeed $X^q-v=(X-v)^q$ over $\mathbf F_p$, so each finite order is
$q$, as is the order at infinity. Its score is
$k\min(a_e,2q-a_e)-2q$. As $0\le q\omega-a_e<2$, the
[normalized score converges](FrobeniusScore.lean#L59-L108) to
$k\min(\omega,2-\omega)-2$. This is the witness calculation in
P.M90542 lines 136–155 and P.M21198 lines 14–48, 65–75.
For $\omega\le1$ and $k\omega>2$ the witness eventually earns
positive score. The separation inequality forces every maximizing
pair to give the identity map.

## Why a best score exists and its direction stabilizes

A positive score is decisive, but even weights give more. Suppose
the prescribed orders at distinct nodes are $2n_v$ and put
$S=\sum_v n_v$. The archive constructs two independent polynomial
pairs with degree bounds $S-G$ and $S+G$ for some $0\le G\le S$.

To see the construction, start with $(1,0)$ and $(0,1)$ at degree
zero. Raise a single order by one. The two pairs are kept in order
of increasing ambient degree.

* If the first pair already meets the new requirement, multiply the
  second pair by the node factor and raise its ambient degree by one.
  At infinity [the factor is one](LocalOrders.lean#L30-L40), so
  increasing the ambient degree supplies the missing order.
* Otherwise [pad the first pair](OrderBasis.lean#L144-L164) to the
  degree of the second, preserving its local expansion at that node.
  Subtract a scalar multiple from the second pair to cancel its first
  possible nonzero coefficient there. Multiply the original first pair
  by the node factor and raise its degree bound by one.

Each step increases the sum of degrees by exactly one and preserves
independence. The determinant has all the prescribed zeros. Factoring
them out [uses up the entire degree budget](LocalOrders.lean#L242-L255),
so only a nonzero constant remains. [Normalize it to one](OrderBasis.lean#L210-L220).
This is P.M80790 lines 157–224 and P.M15191 lines 118–186.

For a coprime quotient $g/f$, count its degree plus each missing
order of agreement. A common multiplier of $f$ and $g$ can make up
the shortfalls, and must pay for each one. This [least possible
degree](OrderCost.lean#L91-L118) is the cost $C$, and the score is
$2S-2C$. A quotient represented by the first basis pair has cost
$S-G$. Any different quotient makes a nonzero determinant with the
first pair, forcing cost at least $S+G$. So the [best score](ScoreBasis.lean#L26-L78)
is $2G$ and every other quotient scores at most $-2G$. This includes
$G=0$. See P.M21141 lines 37–95 and P.M01257 lines 15–59.

For arbitrary real weights $\omega_v\ge0$, scale by $p^e$ and round
down to even weights $a_{e,v}$. Let $M_e$ be the maximum score.
[Frobenius expansion](ScoreExpansion.lean#L197-L230) multiplies the
score and the weights by $p$, preserving optimality. In the zero-score
case, expand both basis pairs to preserve the equal-degree certificate.
Expanding from scale $e$ to scale $e+j$ allows the two maxima to be
[compared at one scale](ScoreLimit.lean#L81-L93). Thus

$$
\left|\frac{M_{e+j}}{p^{e+j}}-\frac{M_e}{p^e}\right|
 \le \sum_v \left|\frac{a_{e+j,v}}{p^{e+j}}-\frac{a_{e,v}}{p^e}\right|
 \le \frac{2k}{p^e}.
$$

Each of the two normalized weights lies in the same interval
$[\omega_v-2/p^e,\omega_v]$. Hence the maxima after normalization
are Cauchy with a nonnegative limit. For a positive limit, fix one
scale at which a winning score after normalization exceeds the sum
of the rounding errors. Expand that winning pair to later scales.
Its normalized score stays positive eventually, so all late winners
[give the same map](ScoreLimit.lean#L175-L203). At limit zero the
selection theorem imposes no such requirement. This proves P.M60514
lines 171–204, P.M54024 lines 49–74 and 129–177, and P.M34018 lines 15–37.

With two weight vectors and distinct selected maps, positive gains
ensure that both maps have stabilized. Compare the two pairs at the
second weight vector. Their scores sum to at most zero there. Changing
back the weights on the first pair costs at most the total absolute
weight change. Passing to the limit gives [the switch bound](ScoreSelection.lean#L85-L106)
of P.M34018 lines 61–78.

Now take all weights equal to $\omega$. The positive Frobenius score
calculated above gives the exact gain $k\omega-2$ when $2<k\omega$
and $\omega\le1$. [Continuity](NodeResponse.lean#L55-L97) covers the
boundary for $k>2$. For $k=2$ the interval reduces to one point,
and the two-node degree bound gives gain zero directly. These are
P.M21198 lines 65–116. The [resulting scalar response](NodeResponse.lean#L99-L113)
proves all four laws for these nodes, including P.M06269 lines 20–27.
Identifying the geometric residual with the response field still
requires the representation described above.
