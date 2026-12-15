# Alpöge’s Lean proofs, deobfuscated · WIP

This independent reading edition gives the Alpöge–Anonymous–Claude proofs descriptive names, mathematical explanations and a trail back to the original Lean declarations.

> **Work in progress.** [Complete source trees for 41 of 41 statements](Edition/STATUS.md) are available as reading drafts. **0 of 41** have a full Lean build and mathematical review here. The [rational abc teaching draft](RationalAbc.lean) still assumes uniform prime selection. [MIT’s checks](https://math.mit.edu/~drew/alpoge-anon-claude/) cover the original projects.

**All-source goal** · [100,481 Lean files across 15 projects](PROGRESS.md) · 39,600 distinct file contents

**[Teaching progress](PROGRESS.md#teaching-translations-by-source-module)** · 587 whole-file translations · [530 checked translations](VERIFICATION.md) · 57 drafts remaining

![Checked teaching translations](.github/teaching-progress.svg)

The checks cover [Mordell arithmetic](VERIFICATION.md#mordell-arithmetic), [rational abc](VERIFICATION.md#rational-abc-and-local-estimates), [Effective Roth](VERIFICATION.md#effective-roth), [Effective Subspace](VERIFICATION.md#effective-subspace) and [counting number fields](VERIFICATION.md#counting-number-fields). Each checked module has a Lean build, a comparison with the archive, an axiom audit and a review of the explanation. A checked proof can still depend on an explicit hypothesis.

<!-- edition-coverage -->
**[Proof library drafts](Edition/)** · 100,481 of 100,481 original paths (100.00%) · 44,128 reading modules · 282,394 proposed names

Coverage measures byte-for-byte source recovery. It includes the 41 unchanged statement files. Lean checks and mathematical review are tracked separately.
<!-- /edition-coverage -->

**Lean builds** · [1,893 of 44,128 library modules](Edition/README.md#lean-build-records) compiled with their renamed imports (4.29%). [See each proof](Edition/STATUS.md#proofs)

![Renamed proof library compiled with Lean](.github/edition-progress.svg)

**Entry checks** · [0 of 56 entries](EntryPoints/README.md#results) checked against the published claims in Lean. All parts checked for 0 of 41 statements.

[Walk through rational abc](RATIONAL_ABC.md) · [Read the guides to all 41 statements](Guides/) · [Browse all 56 proof entry points](EntryPoints/) · [Read the final argument](RationalAbc.lean) · [Start with the cutoff](RationalAbc/Reduction.lean) · [Contribute](CONTRIBUTING.md) · [Open tasks](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues)

**[Effective Roth](EffectiveRoth.lean#L180-L185)** · The teaching proof uses the [same elimination theorem](RationalAbc/Elimination/Assembly.lean#L83) as rational abc. Uniform prime selection remains open. It [constructs the witnesses](EffectiveRoth.lean#L129-L147) using elimination, applies prime selection at [specific levels](EffectiveRoth.lean#L152-L163) and [bounds the cutoff](EffectiveRoth/ExplicitCutoff.lean#L283). [See the assumptions and source comparisons](EffectiveRoth/README.md) or [replay the checks](CONTRIBUTING.md#report-what-you-checked).

**[Effective Subspace](EffectiveSubspace.lean)** · The [reduction](EffectiveSubspace/Reduction.lean#L121) constructs an auxiliary polynomial and proves a Witt vector estimate. The implication from those two inputs to the core bound remains a hypothesis. The [verification notes](VERIFICATION.md#effective-subspace) trace the checked parts to the archive.

**[Effective Mordell for plane curves](MordellPlaneCurves/README.md)** · The [geometric change of model](MordellPlaneCurves.lean#L111-L123) and [arithmetic reduction](MordellPlaneCurves.lean#L148-L155) now give the [plane-curve theorem](MordellPlaneCurves.lean#L161-L164) assuming one [prime-selection estimate with two cutoffs](MordellPlaneCurves/README.md#why-two-cutoffs-matter). The two additional height corollaries use the same assumption.

**[Class groups and number fields](ClassGroupsAndFields.lean)** · A bound for fields unramified outside m gives a bound for [one absolute discriminant](ClassGroupsAndFields/FixedDiscriminant.lean#L23), then a nearly linear bound [after summing over discriminants](ClassGroupsAndFields/NearlyLinear.lean#L33). With the index divisibility law, summing over possible radicals gives a [Malle-type upper bound](ClassGroupsAndFields/MalleUpper.lean#L65-L115). The [ten checked modules](VERIFICATION.md#counting-number-fields) leave the initial field count, divisibility law and torsion bound open.

## Rational abc progress

**The full source route is available as a draft.** Start at [the published theorem](Edition/Statements/AbcInequalityRationalsProved.lean), follow [the pair of inequalities](Edition/P/Arithmetic/E/ExplicitAbcAndPrimeSelection.lean), then [the prime selection argument](Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean) and [the cutoff calculation](Edition/P/PrimeSelection/T/TowerBoundAssembly.lean). All 2,511 modules reachable from the wrapper recover their original source bytes. Names and explanations still need review.

### Standalone teaching draft

**8 of 10 milestones checked in Lean** · 1 mathematical input open · 1 verification milestone open

![Eight of ten rational abc milestones checked in Lean](.github/abc-progress.svg)

Each segment represents one row below. Lean checked the first eight steps together in a [conditional theorem](RationalAbc.lean#L288-L292). Its proof uses only the three standard axioms. The remaining selection bound may account for much of the work. See [verification](VERIFICATION.md) for the separate source comparisons on individual modules.

| Milestone | Status | Read or contribute |
| --- | --- | --- |
| 1. Remove the cutoff for small values of c | Lean-checked | [Reduction](RationalAbc/Reduction.lean) |
| 2. Obtain a second estimate by varying the exponent | Lean-checked | [Logarithmic gap](RationalAbc/LogGap.lean) |
| 3. Choose admissible dimensions and control the factorial term | Lean-checked | [Parameters](RationalAbc/Parameters.lean) · [Size](RationalAbc/Size.lean) |
| 4. Bound the explicit cutoff by a double exponential | Lean-checked | [Growth](RationalAbc/Growth.lean) · [Height](RationalAbc/Height.lean) · [Cutoff](RationalAbc/Cutoff.lean) |
| 5. Establish the harmonic inequality at powers of two | Lean-checked | [Harmonic estimate](RationalAbc/Harmonic.lean) |
| 6. Combine the inputs using the same cutoff for both conclusions | Lean-checked | [Large case](RationalAbc/LargeCase.lean) · [Prime selection](RationalAbc/PrimeSelection.lean) · [Final step](RationalAbc.lean) |
| 7. Construct the homogeneous polynomial certificate | Lean-checked | The [auxiliary polynomial](RationalAbc/Auxiliary.lean) satisfies the three vanishing conditions. [Elimination](RationalAbc/Elimination/Assembly.lean#L83) supplies the remaining argument to the [certificate construction](RationalAbc/Certificates.lean#L26-L28). |
| 8. Derive the radical bound from the certificate and prime selection | Lean-checked | [Both membership stages](RationalAbc/Membership.lean) and the [contradiction at the selected prime](RationalAbc/WeightedPoint.lean) |
| 9. Prove uniform prime selection with the original vanishing condition | Open | [The outer square](RationalAbc/UniformTransfer.md) follows from a preliminary prime estimate and a pointwise transfer. The [preliminary estimate](RationalAbc/PreliminarySelection.md) uses [both grid extensions](RationalAbc/FullTransfers.md#what-remains). The [length bound](RationalAbc/LocalEstimate/LengthBridge.lean#L116) is proved for supplied samples. The [rule estimate](RationalAbc/RuleRescaling.md#two-estimates-must-use-the-same-lengths) still needs to produce suitable samples. The [integer frame](RationalAbc/IntegerSupply.md) explains how one prime serves all the rules. The [pointwise transfer](RationalAbc/UniformTransfer/Pointwise.md) is proved and used in the [combined reduction](RationalAbc.lean#L306-L310). The local argument now has [height and scale bounds](RationalAbc/LocalEstimate.md), [Gaussian slab and box estimates](RationalAbc/LocalEstimate/Gaussian.md), [local division and congruence transfer](RationalAbc/LocalEstimate/Division.md) and the [translated span](RationalAbc/LocalEstimate/TranslatedSpan.md). The [lift and projection argument](RationalAbc/LocalEstimate/Projection.md) then rules out low-weight coefficients. [Grid shifts and units](RationalAbc/LocalEstimate/GridShifts.md) explains how the finite grid forces nilpotence. The single-pair input [`SingleExchange`](RationalAbc/SingleExchange.md) of the [common level model](RationalAbc/ExchangeLaw.lean#L84-L92) uses three further hypotheses on a Hadamard fibre with the [sampling laws](RationalAbc/ExchangeUniformity.lean#L119-L134). The [projective construction](RationalAbc/ProjectiveExchange.md) gives the disjoint-set test and reduces the affine identity to the pair identity on the projective line. The projective laws, that pair identity and agreement with the cone operations remain inputs. |
| 10. Check the complete translated result against the public statement | Open | Compile, compare the statement and audit the axioms |

The [entry theorem](RationalAbc.lean#L288-L292) `abc_and_logGap_of_selection` uses the original [homogeneous certificate](RationalAbc/Certificates/Construction.lean#L60-L67) and [vanishing test](RationalAbc/WeightedPoint/Vanishing.lean#L57-L65). Its only hypothesis is uniform prime selection. The [local estimate theorem](RationalAbc.lean#L306-L310) supplies both grid extensions. The [recursive grid argument](RationalAbc/RecursiveGrid.md) shows how the second extension follows from a translated polynomial. The [sampled rule theorem](RationalAbc.lean#L315-L318) uses the [local length proof](RationalAbc/LocalEstimate/LocalEstimateProof.lean#L54). It leaves one hypothesis, `RawRuleEstimate sampledLengthModel explicitGrowth`. This hypothesis must produce samples satisfying all the arithmetic rules together. Both conclusions remain conditional.

The [optional integration draft](Integration/) connects elimination and uniform selection to original project 11 lemmas. It still depends on 2,334 upstream modules. Its full build is pending. [Constructing the coefficient projections](Integration/CoefficientProjections.md) follows the grid argument through [110 declarations](data/coefficient-projections.tsv).

## How do we find the auxiliary polynomial?

Fix the total degree. Each available monomial gives one unknown coefficient. In every frame, certain coefficients must vanish before and after a power substitution. Each forbidden coefficient gives a linear equation. There are infinitely many possible powers, so a finite dimension count needs justification.

1. The [mean](RationalAbc/Weights/Mean.lean) and [tail](RationalAbc/Weights/Tail.lean) estimates give a [strict weighted inequality](RationalAbc/Weights/Dimension.lean) between the mass of the equations and the mass of the unknowns.
2. The [frame](RationalAbc/Weights/Frame.lean) and [substitution](RationalAbc/Weights/Substitution.lean) bounds show that a column can affect only rows of at most its weight.
3. The [kernel argument](RationalAbc/Weights/Kernel.lean) finds a weight cutoff with more columns than rows. A finite selection of columns already suffices. Extending the solution by zero solves all equations.
4. [Reconstruct the polynomial](RationalAbc/Weights/Support.lean) from this vector. Distinct columns give distinct monomials, so at least one coefficient survives.
5. [Convert support into divisibility](RationalAbc/Auxiliary/Divisibility.lean). A gap of size $g$ gives a factor $U_0^g$ after evaluating at $(U^e V,A)$.
6. [Bound the loss from differentiation](RationalAbc/Auxiliary/Derivative.lean) by expanding in two new Witt variables. The substitution that introduces them fixes $U_0$, so the same power divides every coefficient of the expansion.
7. [Apply the estimate in three frames](RationalAbc/Auxiliary/Vanishing.lean). The identity, swap and shear give the three test points for the same polynomial.

The standalone theorem [`Auxiliary.auxiliary_polynomial`](RationalAbc/Auxiliary.lean) proves the existence statement in P.M53904, lines 56–59, using only Mathlib and the reading edition.

## How does the polynomial give a certificate?

[Elimination](RationalAbc/Certificates/Construction.lean#L28-L37) would give a nonzero homogeneous binary form of degree $\delta$ whose [lift](RationalAbc/Certificates/Lift.lean) lies in the derivative ideal of the auxiliary polynomial. The ideal allows arbitrary multipliers. The certificate bounds their weight by $\delta$.

The lift has exact weight $\delta$, so [projecting the ideal expression](RationalAbc/Certificates/Ideal.lean#L160-L200) to this weight preserves the lift. Each nonzero derivative has nonnegative weight, leaving at most $\delta$ for its multiplier. The [derivative estimates](RationalAbc/Certificates/Derivative.lean) put the other factor in the [certificate space](RationalAbc/Certificates/Construction.lean#L89-L116). This proves [`certificate_from_balance`](RationalAbc/Certificates.lean#L24-L28) with elimination as its argument. [The second projection of the assembly](RationalAbc/Elimination/Assembly.lean#L83) supplies it.

## Why does the terminal polynomial belong to the second space?

In [stage one](RationalAbc/Membership/FirstStage.lean), substitute coordinates for each factor and [expand in Taylor terms](RationalAbc/Membership/FactorMembership.lean). Above the degree bound $N$, the derivative vanishes. For weights between $1$ and $N$, the evaluated monomial lies in the relation space. Below weight one, the vanishing condition supplies the required power of the factor. The bounds on the remaining multipliers put the embedded certificate space in the first stage.

To see exactly where stage one enters, read [the intermediate theorem](RationalAbc.lean#L264-L271). It takes first-stage membership as a hypothesis and uses weight transfer to reach stage two. [The combined theorem](RationalAbc.lean#L253-L259) supplies the proof of that hypothesis.

In [stage two](RationalAbc/Membership/SecondStage.lean), let $h$ be the certificate of degree $\delta\le\kappa$. We need [two decompositions](RationalAbc/Membership/BinaryForms.lean) of the same polynomial, one for each $\ell\in\{Y,X+Y\}$.

$$
(Y(X+Y))^{2\kappa+1}=h q_1+\ell^{3\kappa+2}q_2.
$$

The substitution $(X,Y)\mapsto(-X,X+Y)$ exchanges the two linear forms and fixes their product. After lifting, the first term uses stage one and the second contains the required power of $\ell$. The cofactor $q_1$ has degree $4\kappa+2-\delta$, keeping the combined weight at most $4\kappa+2$. Each point weight is at most $1/4$, giving the second bound $(2\kappa+1)/2$.

## Why must the chosen prime avoid $bc$?

Assume the logarithmic radical bound fails and order the summands so $a\le b$. [Factor each of $a,b,c$](RationalAbc/Factorization.lean) and use the factors to [construct a weighted integer point](RationalAbc/WeightedPoint/PointWeights.lean). The [polynomial bounds](RationalAbc/WeightedPoint/PolynomialBounds.lean) allow [prime selection](RationalAbc/WeightedPoint/Selection.lean) at height $4\log c$ with the integer to avoid set to $bc$.

The lift of $(Y(X+Y))^{2\kappa+1}$ belongs to the second space, so the vanishing test forces its value to be zero. [Evaluation at the point](RationalAbc/WeightedPoint.lean#L40-L66) gives $(bc)^{p^m(2\kappa+1)}$ in characteristic $p$. Since $p$ divides neither $b$ nor $c$, this value is nonzero. [Read the full argument](Integration/PrimeAvoidingBC.md).

## How much of elimination can I read on its own?

The [standalone assembly](RationalAbc/Elimination/Assembly.lean#L66-L83) supplies all 27 inputs. The [guide to the argument](RationalAbc/Elimination.md) follows the dependencies and explains how a single reduction to level zero gives two conclusions. [Compare the original proofs](Integration/Elimination.lean#L57-L108).

| Input | What it gives |
| --- | --- |
| [1. Polynomial dependence](RationalAbc/Elimination/PolynomialDependence.lean) | A bound on the length of a family of algebraically independent polynomials. |
| [2. Subspace reduction](RationalAbc/Elimination/SubspaceReduction.lean) | A smaller subspace with the same image under a linear map and control of high powers. |
| [3. Box remainder](RationalAbc/Elimination/BoxRemainder.lean) | A unique representative modulo the ideal, with each exponent below the corresponding leading power. |
| [4. Weight of the remainder](RationalAbc/Elimination/WeightedRemainder.lean) | Each reduction lowers the outer monomial weight while preserving the bound on combined weight. |
| [5. Divisor support](RationalAbc/Elimination/Support.lean) | A divisor of a nonzero polynomial introduces no new variables. |
| [6. Eliminate a variable](RationalAbc/Elimination/EliminateVariable.lean) | From an irreducible polynomial and a second polynomial it does not divide, find a nonzero element of their ideal that omits a chosen variable. |
| [7. Clear denominators](RationalAbc/Elimination/LeadingCoefficient.lean#L390) | Construct a relation whose nonzero leading coefficient uses only the retained variables. |
| [8. Take a determinant](RationalAbc/Elimination/DeterminantPower.lean#L225) | Count low-weight rows to bound the ideal power. Row and column weight offsets cancel in each determinant term. |
| [9. Reduce ideal powers](RationalAbc/Elimination/IdealPowerReduction.lean) | For a polynomial ideal $J$ in $n$ variables over an infinite field, use inputs 1 and 2 to choose $n+1$ elements generating an ideal $I$ with $J^{s+j} ⊆ I^j$ for some fixed $s$ and every $j$. |
| [10. Descend from an ideal power](RationalAbc/Elimination/IdealPowerDescent.lean) | From a nonzero polynomial in $J^r$ of weight at most $cr$, extract one in $J$ using the same variables and with weight at most $(n+2)c$ in $n$ variables. |
| [11. Preserve downward-closed support](RationalAbc/Elimination/ClosedSupportDerivative.lean) | A Witt carry uses lower coordinates in its slot. Closing the allowed coordinates downwards keeps each derivative in the same support. |
| [12. Translate on the complementary coordinates](RationalAbc/Elimination/ComplementTranslation.lean) | Extract coefficients in the complement of a downward-closed set. The inner weight and outer weight together stay within the original budget. |
| [13. Choose the pure powers](RationalAbc/Elimination/ClosedSupportPower.lean#L62) | Scale the Witt weights to integers and apply the determinant estimate on the complementary coordinates. |
| [14. Ideal powers](RationalAbc/Elimination/IdealPowerDerivative.lean) | The derivative weight budget grows in proportion to the power of the ideal. |
| [15. Product weights](RationalAbc/Elimination/ProductWeights.lean) | The smallest and largest weights in the product bound the sum of any two factor weights. |
| [16. Extract an irreducible factor](RationalAbc/Elimination/IrreducibleFactor.lean) | Use the two product weight bounds to find an irreducible factor that preserves the required derivative vanishing. |
| [17. Find a nonzero Witt derivative](RationalAbc/Elimination/LevelZeroStrict.lean#L82-L109) | If all first Witt derivatives at level zero vanished, the polynomial would be a $p$th power, contradicting irreducibility. |
| [18. Remove one higher coordinate](RationalAbc/Elimination/CoordinateRemoval.lean#L86) | Remove a positive-level coordinate from the allowed support at a cost of twice the weight increment. |
| [19. Reduce to level zero](RationalAbc/Elimination/LevelZeroInduction.lean#L108) | Remove coordinates of maximal remaining level first. A final ideal-power estimate gives the input to both conclusions. |
| [20. Lift a homogeneous form at level zero](RationalAbc/Elimination/HomogeneousLiftLevelZero.lean) | Choose a maximal residue exponent and differentiate to recover an ordinary homogeneous form with a controlled weight cost. |
| [21. Vanishing on a one-slot grid](RationalAbc/Elimination/OneSlotGrid.lean) | Count root multiplicities in a single-variable polynomial to extend vanishing from the integers $0$ through $B$ when $B < p$. |
| [22. Commute a slot slice with translation](RationalAbc/Elimination/SlotSlice.lean) | Fix the exponents in the other slots. A translation in the chosen slot fixes those variables, so we can extract their coefficient before translating. |
| [23. Reduce the one-slot zero criterion to level zero](RationalAbc/Elimination/OneSlotCriterion.lean) | Raise to a power, round the weight and vanishing bounds, then use the level-zero reduction. Input 19 supplies the reduction. |
| [24. Extend the grid criterion to every dimension](RationalAbc/Elimination/MultislotCriterion.lean) | Induct on the slots, taking coefficient slices and applying the one-slot bound. Input 23 supplies the one-slot criterion. |
| [25. Extend grid vanishing to every integer point](RationalAbc/Elimination/GridExtensionCore.lean) | Pull back each derivative by the grid substitution. [Strict vanishing survives](RationalAbc/Elimination/GridVanishingTransport.lean) over commutative rings. Apply the zero criterion in every dimension and evaluate at the chosen point. |
| [26. Construct a homogeneous certificate](RationalAbc/Elimination/ClosedFieldElimination.lean#L50) | Descend from an ideal power and lift a homogeneous form over an algebraically closed field. |
| [27. Return to the original field](RationalAbc/Elimination/BaseFieldElimination.lean#L127) | Apply a linear functional that preserves a chosen nonzero coefficient and commutes with multiplication by base-field polynomials. |

Input 7 uses a [weighted filtration](RationalAbc/Elimination/WeightedFiltration.lean). Reducing high powers puts every element of the quotient into a bounded part of the filtration. This makes the quotient finite as a module, so the auxiliary variable satisfies a monic polynomial.

The first result extends vanishing from the factorial grid. The [choice of grid](RationalAbc/PreliminarySelection.md#why-two-grids-appear) also uses a recursive bound. The [recursive proof](RationalAbc/RecursiveGrid/Assembly.lean#L83-L105) constructs its own elimination witness by induction on the rank of the polynomial.

Run `python3 scripts/check_abc.py` to build and audit the main results. With [archive parts 10 and 11](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) in one directory, `python3 scripts/check_abc.py ARCHIVE_DIR` also checks the translated statements against project 11. Add [`--all-weights`](CONTRIBUTING.md) to compare the 460 mapped declarations across the weighted-count, certificate, weighted-point, membership and local estimate proofs.

## Where does the exponent come from?

Let $a$ and $b$ be positive coprime integers, $c=a+b$, and $R$ the product of the distinct primes dividing $abc$. Suppose that for each $j\ge 2$ we have a cutoff $B$ above which

$$
\log c \ge B \quad\Longrightarrow\quad
\left(1-\frac1j\right)\log c < \log R.
$$

Take $j=n+2$. The reciprocal of $1-1/j$ is exactly $1+1/(n+1)$. Exponentiating gives the desired bound on $c$ in terms of $R$.

Below the cutoff, $c < e^B \le 4^B$. The second estimate bounds $B$ by a double exponential with top argument $12j+65$. The lemma `four_pow_le_tower` shows how to absorb $4^B$ into a triple exponential with top argument $12j+66$. Substituting $j=n+2$ gives the $12n+90$ in the published statement.

Both factors are at least one, so their product works in both cases. The [walkthrough](RATIONAL_ABC.md) traces how the proof obtains **both estimates for the same cutoff**.

**Try $1+8=9$ with $n=0$.** The distinct primes are $2$ and $3$, so $R=6$. We get $j=2$, exponent $2$ and top argument $12n+90=90$. Here $R^2=36$ already exceeds $9$. The [case split in Lean](RationalAbc/Reduction.lean#L74-L82) tests $\log 9$ against the cutoff. The [outer square](RationalAbc/Height.lean#L21-L23) alone gives $B_2\ge10^8$ since $k\ge1$. Thus the proof takes the small case. For a triple where the large-case radical estimate actually fails, see [$1+80=81$](RATIONAL_ABC.md#4-a-small-test-case-for-contributors).

Why does the cutoff contain $12j+65$? Set $q=\lfloor j/11\rfloor$ and $h=4j-q-2$. Bounding a cubic polynomial over blocks of eleven costs $3q$ in the exponent. The depth contributes $3h$. These floor terms cancel, leaving $54+15+1+3q+3h=12j+64$, one below the published upper bound. See [the calculation](RationalAbc/Cutoff.lean).

## Follow the source

The 14 [original archives and hashes](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) contain 15 projects. The [rational abc proof](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved) belongs to project 11.

| Step | Original Lean module | Lines |
| --- | --- | --- |
| Identify the public definitions and target | `Statements.AbcInequalityRationalsProved` | 5–17 |
| Select the first of two inequalities | `P.M51623` | 25–35 |
| Assemble the estimates | `P.M95433` | 21–27 |
| Choose the exponent and cutoff | `P.M12451` | 19, 31–35 |
| Remove the cutoff | `P.M86911` | 5–54 |

The two helper lemmas and main reduction preserve the proof text after reversing the renames and removing the added comments. The specialization in the reduction module, `abc_of_threshold_family`, makes the cutoff an explicit parameter. To check the excerpt locally, run `lake build RationalAbc` with the pinned Lean and Mathlib versions.

## Source indexes

- [Name evidence](data/name-evidence.tsv) records 4,032 comparisons with the public statements or reading drafts. Try `python3 scripts/inventory.py --name w719260` to see the relevant files and lines.
- [The weighted-count index](data/weighted-count.tsv) maps 460 declarations in 47 project 11 modules to their reading names, files and lines. [Reproduce the comparison in Lean](CONTRIBUTING.md#report-what-you-checked) to check all 441 types and the values of 75 definitions and abbreviations. The [volume and lattice estimates](RationalAbc/LocalEstimate/BoxGrowth.lean) include the small growth bound for Witt degree boxes. The [Gaussian regression argument](RationalAbc/LocalEstimate/GaussianRegression.lean) adds the product law for the residual and the joint tail bound. Earlier runs covered [239 declarations in PR #5](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/5), [307 in PR #11](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/11), [326 in PR #14](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/14), [360 in PR #21](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/21), [370 in PR #24](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/24), [397 in PR #28](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/28) and [405 in PR #34](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/34).
- [Name correspondences](data/names.tsv) lists 297 equalities written in the original proof files. Use the project and full declaration name for lookup. A local hypothesis and a global definition can share a short name.
- [Proof entry points](data/targets.tsv) covers 56 files for 41 published statements. Each row counts the modules reachable through imports, including the entry point. Rows overlap.
- [Rational abc imports](data/rational-abc-imports.tsv) lists 2,511 modules in project 11. A dash means there are no project-local imports. An imported module may contain many declarations unused by this result.
- [Archive checksums](data/tarballs.sha256) records the SHA-256 hashes published by MIT for the 14 source archives.

## License

Original contributions to the reading edition are licensed under [Apache-2.0](LICENSE). The [upstream source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) retains its own terms. See [NOTICE](NOTICE) for attribution and scope.

<details>
<summary>Credit and citation</summary>

The original proofs are credited to Alpöge–Anonymous–Claude. Andrew Sutherland published the verification records at MIT. GPT Astra and Cinna Davis prepared this reading edition.

If you use this edition, please credit its authors and cite [itsdavis.com](https://itsdavis.com/) and [this repository](https://github.com/1337isnot1337/alpoge-lean-deobfuscated), ideally linking the exact revision and declaration you used. For mathematical claims, cite the [original proofs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the relevant [verification record](https://math.mit.edu/~drew/alpoge-anon-claude/). For author context, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
