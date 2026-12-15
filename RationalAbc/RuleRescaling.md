# Why selecting the local primes changes the growth bound

The [full-grid reductions](FullTransfers.md) need a local estimate uniform in the number of variables, the depth and the tolerance. P.M56765 lines 104–147 give the change of parameters. With $c$ an upper bound on the number of slots, write

$$
e=1/E,\qquad F=\operatorname{auxiliaryHeight}(c,n,E),\qquad m=(k+1)F^2 .
$$

The local estimate uses the same bound $L(n,m)$ for its lower threshold on $J$ and its penalty on the coefficient heights. This is the definition of `scaledGrowth L`.

## Two estimates must use the same lengths

[The interface](RuleRescaling.lean#L154-L191) groups the source data $W,\zeta,X$ and the two conditions on $\zeta,X$ into one witness. The witness determines a length function for every choice of integer representatives. The [sampled model](LocalEstimate/LengthBridge.lean#L98-L114) makes this choice explicit.

* **Length estimate**, P.M67108 lines 54–61. Given the depths and $n,c,E$, choose $s$ before the prime and the scale. The bounds include $1/F\le s.N\le1$. Every admissible witness at $\sigma\ge m$ and $\sigma^3\le p$ must supply the length bounds after rescaling. The [local proof](LocalEstimate/LocalEstimateProof.lean#L54) supplies all 24 inputs of P.M02305. Its [length bound](LocalEstimate/LengthBridge.lean#L116) holds for each supplied witness.
* **Raw rule estimate**, P.M67108 lines 69–76 and 86–87. For each nonzero $M$ of allowed height choose $q\le 2J^{10}$ avoiding $M$. For each admissible datum choose $p$ avoiding $qM$, the scale $\sigma$, and a witness **before** the representatives $y'$ are specified. The same witness must yield the raw rule inequalities for all compatible $y'$.

The distinction is the order of the quantifiers. A length estimate says what follows **for each** witness. It cannot prove **there exists** a witness. In particular it would be true for an empty witness type. The raw rule estimate has to choose the prime, the data and compatible representatives so that the inequalities hold together.

A [witness](LocalEstimate/LengthBridge.lean#L98-L104) includes a valued space, a residue family, sampled labels, uniformity and the [sampling hypothesis](LocalEstimate/LocalComparison.lean). This hypothesis supplies Gaussian data for admissible labels and eventual grid approximations at odd primes. The [comparison of word evaluations](LocalEstimate/LengthBridge.lean#L25-L94) preserves the polynomial constraints and the number of leaves. Thus both bounds use the same length function even when the integer representatives change.

## Rescale the rule first

[Replace](RuleRescaling.lean#L47-L96) a point threshold $\theta$ by $(1-e)\theta-e$, a weight cutoff $\gamma$ by $(1-e)\gamma+e$, and a factor exponent $g$ by $(1-e)g$. The combination $g+\theta$ then maps to $(1-e)(g+\theta)-e$. Separation gives $\theta\ge 2e$, and $e\le 1/4$ ensures the new point thresholds remain nonnegative. The number of leaves and the conditions on the integer data are unchanged.

[Multiply the raw inequality by $F$](RuleRescaling.lean#L110-L139). If $R$ denotes the original sum of weighted factor exponents minus the cutoff, the new coefficient is $(1-e)R-e$. Since $2e(1-e)\ge e$ and length is nonnegative, this coefficient can be weakened to $(1-e)(R-2e)$. The error satisfies $F/m\le(1-e)/k$. Dividing by $1-e$ gives the required loss $2e$ and error $1/k$.

[The assembled estimate](RuleRescaling.lean#L194-L241) uses $N=(1-e)s.N\,\sigma$. From $s.N\ge 1/F$ we get $s.N\,\sigma\ge(k+1)F$, so $N\ge k$. In the other direction $N\le\sigma$ gives $N^3\le p$.

## The finite set for the explicit growth function

For $L=$ `explicitGrowth`, put $Q=100m^3$ and $K=530\,\operatorname{growthParameter}(n)$. Then $J\ge(Q^{200}3^{100n^2})^K$. [Choose $t$](RuleSizes.lean#L135-L161) with $Q^{200}\le t$, $t^K\le J$ and $5(2\log J+4)^n\le\sqrt{t}$. This reuses the intermediate scale estimate from P.M74499 lines 6–67.

[The requested sizes](RuleSizes.lean#L31-L37) are $t^2$ together with

$$
2t^2+J/Q^{12}+iJ/Q^{13},\qquad 0\le i\le Q^{13}+1.
$$

The [range and count estimates](RuleSizes.lean#L87-L123) give $t^2\le z\le 2J$ for every size and $100n\,\#S\le t^3$. The proof bounds the cardinality by $Q^{13}+3$, allowing repeated entries. The choice of $t$ yields the independent cardinality budget $400Q^{14}\le t^3$.

[Two inputs enter here](RuleSizes.lean#L163-L196). For the arithmetic setting chosen in P.M35315 lines 13–15, `Certified n J t S` stands for existence of the witness with the numerical and scale conditions and the prescribed sizes in P.M12451 lines 15–16. One input constructs it for any set in range and within the budget. The other converts that witness for the requested set into raw prime selection, as in P.M14276 lines 160–168 and P.M24522 lines 327–331. The [final composition](LocalAssembly.lean#L20-L26) combines this route or any other raw rule estimate with the length estimate, both grid extensions and the pointwise bridge.

## How one witness serves every test

Suppose two rules request the same size. Constructing a new lift for each occurrence
could spend the exceptional-prime budget twice. The [size construction](SizeConstruction.md)
works with a finite **set** of sizes and first removes one union of bad primes.
Every surviving prime then works for every size in that set.

1. [Sample the residues](ResidueSampling.md) on one product space. A coupling controls the probability that a prescribed residue and a sampled integer disagree.
2. [Combine the levels](LevelAssembly.md) for one coordinate. The same error appears in a global height estimate and a local distance bound, so the former controls the number of primes that fail the latter.
3. [Pass from witnesses to rule values](WitnessSelection.md). The two weighted sums used for exchange have different powers of the left endpoint. Keep them separate when comparing a global expression with its local length.
4. [Clear denominators and compare ranks](RankSelection.md). A finite list of tests lets us add the exceptional sets before picking the prime.
5. [Choose the integer frame](IntegerSupply.md) and [normalize the potential](PotentialEncoding.md). The proof keeps the errors linear in the total number of leaves.

The [resulting rule estimate](IntegerSupply.lean#L88-L97) is conditional. It assumes arithmetic data,
a height bound, nonnegative degrees, an arithmetic supply, a level-lift estimate,
a realization of the exchange laws and a [grid with the required local data](IntegerSupply.lean#L56-L66).
The [separate recursive-grid proof](RecursiveGrid.lean#L175-L224) reduces its vanishing test
to an [elimination witness](RecursiveGrid.lean#L66). The interpolation argument uses the strict inequality
$B<p$ twice. Higher digits would cost too much weight, and the integers from 0 to $B$ stay distinct modulo $p$.
