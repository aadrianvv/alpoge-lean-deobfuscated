# How the three transfers close the fixed-system reduction

Fix a stage $i$, write $\sigma$ for the slack, and let $N$ be the ambient truncation. Each test asks that translated monomials have weight **strictly greater** than its threshold. A join of tests intersects their spaces. A meet adds their spaces, so a proof can split a polynomial into two sums and use a different test on each. Every summand must still have total weight strictly below $N$.

## A lower bound from an upper bound

A digit $j$ in a slot of depth $d$ has normalized weight $p^{j+1-d}$ on the selected slots. At a common depth $n\ge d$, scale by $p^n/p$ to obtain the integer weight $p^{j+n-d}$. Translate to the grid point and negate the integer weights. Degree at most $-k$ in this filtration now says that every translated monomial has normalized weight at least $kp/p^n$.

[Centred variables](Transfers/Centered.lean#L28-L82) work because translating a variable minus the centre leaves the original variable through all retained digits. [Evaluation of a polynomial difference](Transfers/Centered.lean#L114-L132) preserves a common nonpositive bound. In a product difference, one factor gives that bound and its partner has degree at most zero.

## Relations

[P.M73078 lines 124–246](Transfers/Relation.lean#L142-L268) splits a relation as $Y+(\rho(X)-Y)$ in the Witt ring. The first summand vanishes at the origin, the second on the graph of $\rho$. Applying the positive and negative degree bounds to the Witt sum shows that every surviving term in the expansion has the same total weight as the original monomial.

[The transfer](Transfers/Relation.lean#L345-L417) assumes that weight is greater than $3\sigma N$. Terms of $Y$-weight greater than $\sigma N$ pass the base test. The rest have error weight greater than $2\sigma N$ and pass every stage-$i$ grid test. The degree bound $k$ for $\rho$ explains the separate truncation requirement $k\,w(B)+w_A<N$, where $w_A$ bounds the multiplier.

## Lifted factors

The selected factor has its own depth-one slot with first digit $\pi$. [Translation of the lifted polynomial](Transfers/Factor.lean#L116-L141) uses Frobenius invariance of the integer value modulo $p$. At an expanded grid point the slot stores this value, so $U-\pi$ has translated weight at least one in the active slots.

[The binomial expansion](Transfers/Factor.lean#L143-L208) of $U^E$ gives terms $\pi^j(U-\pi)^{E-j}$. If $j>(g+\sigma)N$, the term passes the singleton test at the origin. Otherwise $E>(g+3\sigma)N$ gives $E-j>2\sigma N$, enough for the grid. For both the factor and relation proofs, congruence to the prescribed points descends from modulus $p^n$ to each slot's own modulus.

## Copied coordinates

[At stage $i$](Transfers/Copy.lean#L170-L214) the copy agrees with the original modulo $p^n$. The copy is absent from every earlier active set. Expand $C$ around that copy using Witt derivatives. The term for $J$ is the derivative evaluated at the copy times the $J$-monomial evaluated at the difference. Differentiating reduces the allowed weight by $w(J)$, exactly the budget for that monomial.

[Keep all terms with $w(J)\le 2\sigma N$](Transfers/Copy.lean#L218-L281). Their weights on earlier active sets are at most $2\sigma N$ because the derivative on copied coordinates costs zero there. The remaining terms pass the current grid test. Equality belongs to the retained sum.

## What remains

[The assembly](FullTransfers.lean#L20-L38) uses the three proofs in the [product argument](ProductExtension.md), then obtains the terminal and fixed-system reductions. The transfer statements take congruence monotonicity as an argument. The assembly supplies it. [The factorial-grid theorem](Elimination/Assembly.lean#L80) gives one passage from a finite grid to **all** integer points. The [recursive proof](RecursiveGrid/Assembly.lean#L83-L105) constructs a witness for the other grid. The preliminary estimate also needs a uniform local choice of primes.

* P.M18430 lines 20–32 and P.M78561 lines 9–22 give the factorial-grid formulation. P.M87160 lines 17–25 and P.M81580 lines 84–124 give the recursive formulation. The same substitution and derivative argument can be used with either bound $B$, provided the zero criterion uses $B$ both in $B(d,n,M)<p$ and in the cube $[0,B(d,n,M)]^d$. In the recursive criterion set the degree parameter to $M\theta$. Conversely the bound $N\le M\theta$ allows weakening the upper weight estimate to $M\theta$.
* A factorial-grid theorem alone does not settle the recursive case by inclusion. For $d=n=M=1$ the bounds are $3$ and $2$, respectively. For $d=2,n=M=1$ the factorial bound is $5$ and the recursive bound is $146$. The minimum used in the fixed system may pick either.
* [Rescaling the local rules](RuleRescaling.md) and [assembling the two local estimates](RuleRescaling.lean#L154-L241) separate the open arithmetic rule estimate from the [length bound for a given sample](LocalEstimate/LengthBridge.lean#L116). [The final composition](LocalAssembly.lean#L20-L26) uses the [pointwise bridge](UniformTransfer/Pointwise.md) for the enlarged system.

### How the same grid argument uses either zero criterion

Fix $B$, a prime $p>B(d,n,M)$ and $\theta>0$. The zero criterion concerns a polynomial in $d$ slots, all of depth $n$, with total weight at most $M\theta$. If it has translated weight strictly above $\theta$ at each integer point of $[0,B(d,n,M)]^d$, the criterion says it is zero. Here is how this yields the required extension for a polynomial $Q$ on slots of possibly different depths.

1. At the image of each grid point under $\Xi$, assume translated weight above $\theta'+\theta$ on the slots $T$. Pick a derivative index $I$ with $w_T(I)\le\theta'$. P.M28137 lines 209–210 give translated weight above $\theta'+\theta-w_T(I)$ for $D_IQ$. This is enough for strict weight above $\theta$ on all slots since $w_T\le w_{\rm all}$.
2. If $Q$ has total weight at most $N$, so does $D_IQ$. Pull it back along the Witt substitution for $\Xi$. The substitution bounds in P.M04901 lines 130–131 and 151–153 give total weight at most $e_0 N\le M\theta$ and preserve strict vanishing at the grid points. Here $e_0$ bounds the total degrees of the entries of $\Xi$.
3. Apply the zero criterion to the pullback. The evaluation identity in P.M04901 lines 97–98 now gives $D_IQ(\Xi(z))=0$ for every integral $z$. Taking all such indices $I$ proves translated weight above $\theta'$ at every $\Xi(z)$.

P.M78561 lines 9–22 and P.M81580 lines 111–124 make precisely this deduction. What differs is the proof of the zero criterion. P.M81580 lines 39–80 construct a polynomial of recursively bounded weight by induction on the number of digit positions. Lines 84–109 use it to rule out a nonzero input on the recursive grid.
