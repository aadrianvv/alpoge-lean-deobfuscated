# How the rational abc argument fits together

The central question is how a small radical could force a **nonzero element of a field to vanish**.
The argument builds a polynomial, chooses a prime, then evaluates that polynomial in characteristic $p$.
The hardest inputs concern what the polynomial can do and what the prime must avoid.

[Read the Lean theorem](Edition/Statements/AbcInequalityRationalsProved.lean) or jump to [the proof that assembles all the inputs](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean). Its three central ingredients are [the polynomial certificate](Edition/P/AuxiliaryPolynomials/A/AuxiliaryPolynomialAndCertificateAssembly.lean), [the prime selection bound](Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean) and [the contradiction by evaluation](Edition/P/Abc/R/RadicalContradictionViaWittEvaluation.lean). These linked drafts include the full chain of renamed imports.

This guide follows project 11 of the Alpöge–Anonymous–Claude release.
[MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved)
apply to the original project. The standalone teaching proof now [reduces both conclusions to the sampled rule estimate](RationalAbc/RuleRescaling.md#two-estimates-must-use-the-same-lengths). Its local length theorem assumes a witness. Constructing witnesses that meet the arithmetic rules remains open. The full renamed project and the optional integration draft are tracked separately.

## Three ways to enter the proof

| Start here | What to look for |
| --- | --- |
| [The original entry point, renamed](EntryPoints/project-11/AbcInequalityRationals.lean#L1-L33) | It imports the final result from P.M51623 and compares the public definitions with the internal ones. |
| [The standalone theorem](RationalAbc.lean#L288-L292) | Uniform prime selection implies both estimates with the original vanishing test. |
| [The optional integration](Integration/RationalAbc.lean#L40-L78) | It supplies both inputs using project 11 lemmas, takes the first estimate, and transports it to the public statement. |

Read the [original modules](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) alongside this guide.
The [inventory instructions](CONTRIBUTING.md#trace-the-mathematics) explain how to display numbered lines from the archives.
For the original assembly, start with P.M51623 lines 25–37 and P.M95433 lines 21–27.

## 1. One cutoff, two estimates

Let $a,b$ be coprime positive integers, $c=a+b$, and $R=\prod_{p\mid abc} p$ over distinct primes.
Write $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. Unsubscripted logarithms are natural.
For each integer $j\ge 2$ the proof uses a single cutoff $B_j$ satisfying

$$
B_j\le T_2(12j+65),\qquad
\log c\ge B_j\quad\Longrightarrow\quad
(1-1/j)\log c < \log R.
$$

The [size estimate](RationalAbc/Cutoff.lean#L38-L82) and [large-case implication](RationalAbc/LargeCase.lean#L58-L82)
must refer to the same cutoff. An existence result for an unspecified threshold would lose the explicit constant.

**Fix the desired exponent.** Put $j=n+2$ for $n\ge0$. The reciprocal of $1-1/j$ is $1+1/(n+1)$.
Above the cutoff this gives $c\le R^{1+1/(n+1)}$. Below it, $c<e^{B_j}\le4^{B_j}\le T_3(12j+66)$.
The last step uses $T_2(x+1)=T_2(x)^2$ and $T_2(x)\ge2$.
Both factors are at least one, so [the two cases give](RationalAbc/Reduction.lean#L60-L111)

$$
c\le T_3(12n+90)\,R^{1+1/(n+1)}.
$$

**Fix the triple instead.** For $c\ge4$ and $x=\log_2\log_2\log_2 c>78$, take $j=\lfloor(x-66)/12\rfloor$.
If $j\ge2$, the [change of base estimate](RationalAbc/LogGap.lean#L29-L65) gives $T_2(12j+65)\le\log c$.
The floor also gives $x-78<12j$. The result is $\log c-\log R\le12\log c/(x-78)$.
[The proof handles $j<2$ separately](RationalAbc/LogGap.lean#L68-L121), since then $x-78\le12$ and $\log R\ge0$.
This is the second estimate in the pair. Only the first is needed for the stated rational abc theorem.

## 2. Which data determine the cutoff?

[Size](RationalAbc/Size.lean#L18-L36) and [Parameters](RationalAbc/Parameters.lean#L15-L38) choose the following values.

| Quantity | Value |
| --- | --- |
| Depth exponent and depth | $h=4j-\lfloor j/11\rfloor-2$, $m=2^h$ |
| Number of power factors per entry | $r=600j$ |
| Scale and degrees | $t=40(m+1)^2$, $D=10t(2h+5)$, $N=2D+77t$ |
| Certificate degree bound | $\kappa=(2(m+1)+2)N(2m)!(N+1)^{2m}$ |
| Size parameter | $k=(r+2)^3(N+1)+4\kappa+2$ |

Let $H$ denote `heightEnvelope explicitGrowth`. The formula is $B_j=H(3r+5,2,m+1,k)+2$.
There are $3r+5$ variables, three relations and $3r+2$ factor indices. Their common cardinality bound is $3r+5$.
The second argument counts two stages. The third counts Witt coordinates from level zero through $m$.

To see the linear dependence on $j$, [the height estimate](RationalAbc/Height.lean#L39-L42) and the
[explicit growth calculation](RationalAbc/Cutoff.lean#L38-L77) give

$$
\log_2 B_j \le 2^{54}j^2(j+300)(m+1)^3
\le 2^{54+15+3\lfloor j/11\rfloor+1+3h}\le 2^{12j+65}.
$$

Here $j^2(j+300)\le2^{15+3\lfloor j/11\rfloor}$ and $(m+1)^3\le2^{1+3h}$. The floor terms cancel. The displayed exponent actually simplifies to $12j+64$, so the final bound has one unit of slack.
This rearrangement only explains the arithmetic of the bound. It does not establish prime selection.

## 3. From the certificate and prime selection to the radical bound

The [standalone theorem](RationalAbc.lean#L288-L292) uses the [elimination proof](RationalAbc/Elimination/Assembly.lean#L83) and assumes a uniform prime-selection bound. The [more explicit reduction](RationalAbc.lean#L306-L310) uses both the [factorial](RationalAbc/Elimination/Assembly.lean#L80) and [recursive](RationalAbc/RecursiveGrid/Assembly.lean#L104) grid extensions. Two local estimates for the same model remain open.
The [membership proof](RationalAbc/Membership.lean) connects them to the radical estimate.

### Build a certificate

The [harmonic estimate](RationalAbc/Harmonic.lean#L18-L26) uses $q=3$, $i=5t$ and $T=20t/\log 2$.
It controls the [weighted count of constraints](RationalAbc/Weights.lean#L21-L31) in the
[auxiliary polynomial construction](RationalAbc/Auxiliary.lean).
For each eligible prime $p>\max(r,\kappa)$, work over the algebraic closure of the field with $p$ elements.
P.M53904 lines 56–59 give a nonzero Witt-coordinate polynomial of exact weight $N$, with separate
coordinate bounds $N-D-i$ and simultaneous vanishing conditions.

Write $a=U^e V$ in Witt coordinates. The [three frames](RationalAbc/Auxiliary/Frames.lean)
send $(a,A)$ to $(a,A)$, $(A,a)$ and $(a-A,A)$. For every $e$ prime to $p$, the
[support gap](RationalAbc/Auxiliary/Divisibility.lean) forces divisibility by $U_0^{(e-1)D p^m}$
in each frame. Here $U_0$ is the zeroth coefficient of $U$.
If a [coefficient derivative](RationalAbc/Auxiliary/Calculus.lean) has normalized weight $w$,
the [derivative estimate](RationalAbc/Auxiliary/Derivative.lean) costs at most $(e+m)w$ in
normalized order. This gives the [required lower bound](RationalAbc/Auxiliary/Vanishing.lean)
$(e-1)D-(e+m+1)w$ because $w$ is nonnegative.

The [first projection of the assembly](Integration/AuxiliaryPolynomial.lean#L59-L73) gives this auxiliary polynomial.
The [elimination lemma](RationalAbc/Elimination/Assembly.lean#L83), applied in the [certificate construction](RationalAbc/Certificates/Construction.lean#L28-L37), then gives a nonzero homogeneous
binary form $f$ of degree $\delta\le\kappa$. Its lift belongs to the ideal generated by derivatives of weight
at most $4m+3$. The [certificate](RationalAbc/Certificates/Construction.lean#L60-L67) needs a further bound
on the multiplier of each derivative.

[Project to weight $\delta$](RationalAbc/Certificates/Ideal.lean#L160-L200). This fixes the lift of $f$.
A term with a derivative of weight $u$ survives only with a multiplier of weight $\delta-u\le\delta$.
[Construction](RationalAbc/Certificates/Construction.lean#L89-L134) puts the derivative in the certificate space.
The restriction $1\le e\le r<p$ ensures $p$ does not divide $e$, and the vanishing loss is at most $(e+m+1)(4m+3)$.

The [second projection](RationalAbc/Certificates.lean#L49-L51) produces a [separate family](RationalAbc/Certificates/Family.lean)
at dyadic depths. The rational abc cutoff uses the first projection together with elimination.

### Select a suitable prime uniformly

[PrimeSelection](RationalAbc/PrimeSelection.lean#L42-L53) asks for a prime $p>k$ avoiding a nonzero integer $M$,
with an additional vanishing property. The [uniformity requirement](RationalAbc/LargeCase.lean#L39-L43) fixes
two thresholds to the same value $H(3r+5,2,m+1,k)$ before seeing the individual integer point.
Increasing both by two only restricts permitted inputs, as [monotonicity](RationalAbc/PrimeSelection.lean#L55-L65) shows.

The [pointwise transfer](RationalAbc/UniformTransfer/Pointwise.md) turns a polynomial factor into four coordinates. It recovers the original vanishing test by reversing the substitution at a compatible Witt point.
The [integration](Integration/UniformSelection.lean#L22-L49) combines a [local estimate](Integration/LocalEstimate.lean)
with a [family of lifts](Integration/Lifts.lean#L165-L207). P.M67108 lines 54–61 and P.M54950 lines 17–19 state these inputs.
[How the rules are converted](Integration/LocalBounds.md#carrying-the-rules-across) explains why both inputs use the same lengths.
The [local parameter choice](RationalAbc/LocalEstimate/Choice.lean) works for all subsequent scales and primes.
[Why the explicit height suffices](RationalAbc/LocalEstimate.md) explains the product over the Witt coordinates and the four inequalities on this choice.
The [Gaussian estimates](RationalAbc/LocalEstimate/Gaussian.md) control the mass lost when the construction
shifts any subset of the Witt coordinates.
[Local division](RationalAbc/LocalEstimate/Division.md) uses a finite geometric sum to divide at a point.
The same translation shows why replacing integer points by congruent representatives preserves the constraints.
[Why common vanishing gives a span](RationalAbc/LocalEstimate/TranslatedSpan.md) shows how the local proof uses finite-dimensional duality and where the kernel enters.
[Why the low-weight projections vanish](RationalAbc/LocalEstimate/Projection.md) follows the coefficient argument from the grid to the dual of the truncated space.

Here $H$ bounds thresholds for input height and polynomial coefficients. It gives no upper bound on the selected prime.
A coefficient $u$ must satisfy $Q\log\max(1,|u|)\le J$. Raising $Q$ makes this condition stronger.
The concrete [terminal test](RationalAbc/WeightedPoint/Vanishing.lean#L57-L65) requires **every** element of a particular
submodule to vanish at the Witt point determined by the integer data.

### Deduce the large-case inequality

Assume $\log c\ge B_j$ and $\log R\le(1-1/j)\log c$. Exchange $a,b$ if necessary so $a\le b$.
The cutoff ensures $\log c\ge2$, hence $c\ge4$. Take $J=4\log c$ and $M=bc$.

1. [Factor each entry](RationalAbc/Factorization.lean#L17-L56) as $x=W\prod_{e=1}^r U_e^e$, with pairwise coprime bases.
   The weighted sum $\sum_e(e-1)\log U_e$ is at least $(1-2/r)\log x-\log\operatorname{rad}(x)$.
   Lean indexes the group with exponent $e$ by $e-1$.
2. [Construct an integer point](RationalAbc/WeightedPoint/PointWeights.lean#L61-L120) from $a,b$, the three residuals and all the bases.
   The first two weights are $\log a/J$ and $\log b/J$. All other weights equal $1/4$.
   The small-radical assumption enters the first weighted inequality. The [second](RationalAbc/WeightedPoint/PointWeights.lean#L281-L303)
   uses $c\le 2b\le b^2$. Both must clear their respective thresholds by at least $1/k$.
   For example, $(3\kappa+2)(\log b+\log c)/J\ge 3(3\kappa+2)/8$ exceeds
   $(2\kappa+1)/2$ by at least $(\kappa+2)/8\ge 1/k$, since $k\ge4$.
3. [Apply prime selection](RationalAbc/WeightedPoint/Selection.lean#L41-L74). The prime avoids $bc$ and exceeds $k$,
   so it exceeds both $r$ and $\kappa$. The certificate is therefore available at this very prime.
4. [The first stage](RationalAbc/Membership/FirstStage.lean) embeds the certificate space.
   For each factor, [substitute its coordinates](RationalAbc/Membership/CoordinateSubstitution.lean) and
   [expand in Taylor terms](RationalAbc/Membership/FactorMembership.lean). Above weight $N$ the derivative is zero.
   From $1$ to $N$ the evaluated monomial lies in the relation space. Below $1$ vanishing supplies the required power of the factor.
   [The second stage](RationalAbc/Membership/SecondStage.lean) puts the lift of $P=(Y(X+Y))^{2\kappa+1}$ in the terminal space.
   For each $\ell\in\{Y,X+Y\}$ it uses a [decomposition](RationalAbc/Membership/BinaryForms.lean) $P=fq_1+\ell^{3\kappa+2}q_2$.
   The cofactors may differ between the two tests. In both, the degree $4\kappa+2-\delta$ of $q_1$ leaves
   $\delta$ for the multiplier in the certificate. The total fits under $k$, and the point weights of at most $1/4$
   give the bound $(2\kappa+1)/2$ on the lift of $P$.
5. [Evaluate in characteristic $p$](RationalAbc/WeightedPoint.lean#L51-L80). The vanishing test forces

$$
0=\left(b^{p^m}\big(a^{p^m}+b^{p^m}\big)\right)^{2\kappa+1}
 = (bc)^{p^m(2\kappa+1)}.
$$

The last equality is Frobenius applied to $a+b=c$. The right side is nonzero because $p\nmid bc$.
This contradiction rules out the assumed small radical above the cutoff.

## 4. A small test case for contributors

Take $1+80=81$. The radical is $2\cdot3\cdot5=30$. At $j=5$ we have $30^5=24,300,000<81^4=43,046,721$.
Thus the strict large-case radical inequality really can fail for a small triple.
The actual $r=3000$ and $k>r$ already force $B_5>\log 81$ by the [outer square](RationalAbc/Height.lean#L21-L23).

For a hand calculation of the factorization alone, choose $r=3$.
A prime of exponent $v$ enters group $e=\lfloor v/q\rfloor$ with power $q=\lceil v/r\rceil$.
This gives $80=5\cdot4^2$ and $81=9^2$, with all unused bases and residuals equal to one.
To test only the final field arithmetic, choose $p=7$, $m=1$, $\kappa=1$.
Then $b\equiv3$ and $c\equiv4$, so the displayed value is $(3\cdot4)^3\equiv6\pmod7$.
This prime is too small for the actual construction. No certificate or vanishing claim is being made for this example.

For a separate check of the [two decompositions](RationalAbc/Membership/BinaryForms.lean), take $\kappa=1$ and $f=X$.
Then $P=Y^3(X+Y)^3$ has degree six and the required power is five. Modulo $X$, both $Y^6$ and $(X+Y)^6$ equal $P$.
Thus for either choice of $\ell$ we can take $q_2=\ell$ and $q_1=(P-\ell^6)/X$.
The two cofactors have degrees one and five, respectively.

## 5. Read further

[555tery](https://github.com/555tery) has contributed detailed notes on
[the two inputs to the homogeneous certificate](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/2#issuecomment-7718235876)
and [the contradiction in characteristic $p$](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/3#issuecomment-7718176488).
The corresponding source passages are P.M58921 lines 41–50 and P.M03901 lines 62–83.
P.M03901 lines 85–92 handle either ordering of the two summands.

## 6. Checks worth isolating in a contribution

- **Boundary cases.** Test the factorization at $x=1$, and the first-stage exponent at $e=1$.
  [Natural subtraction](RationalAbc/WeightedPoint/Basic.lean#L35-L39) truncates at zero, so a factor with exponent zero contributes one.
- **Transfer of definitions.** Compare [the standalone recursion](RationalAbc/WeightedPoint/Vanishing.lean#L35-L55) with P.M56484 lines 82–87.
  [The two equalities](Integration/Contradiction.lean#L13-L20) compare the whole filtration and prime-selection predicate at arbitrary stage counts.
  The [archive check](CONTRIBUTING.md#report-what-you-checked) tests both by definitional equality.
- **Final statement.** Compare [the public target and axiom query](Integration/RationalAbc.lean#L70-L78) with the
  [original entry point](EntryPoints/project-11/AbcInequalityRationals.lean). Record the exact build and axiom output
  when available. The presence of a query in a source file does not establish its result.
