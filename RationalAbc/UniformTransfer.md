# Why prime selection needs the outer square

The [large-case argument](../RationalAbc.lean) needs [a single function of four natural numbers](LargeCase.lean#L39-L43) to supply both thresholds in [prime selection](PrimeSelection.lean#L42-L53). A lower threshold $J_0$ restricts the input height $J$. The coefficient parameter $Q$ requires $Q\log\max(1,|c|)\le J$ for every coefficient $c$. Increasing either parameter restricts the inputs, so [monotonicity](PrimeSelection.lean#L56-L65) lets us raise them to a common value.

## Two inputs with different jobs

1. The [preliminary estimate](UniformTransfer.lean#L27-L52) must hold uniformly over the finite index sets. The positions of factors and their integer values are specified first. A prime $q\le 2J^{10}$ avoiding $M$ must work for every admissible choice of numerators $y$, denominator exponents $e$ and relations $\rho$ presented afterwards. The relations vanish at $y_l/q^{e_l}$. The final prime $p>k$ may depend on these data. It avoids $qM$ and must give [terminal vanishing](WeightedPoint/Vanishing.lean#L57-L65) for **every** integral $z$ satisfying $q^{e_l}z_l\equiv y_l\pmod{p^n}$. See project 11, P.M44363 lines 22–36 and P.M35199 lines 26–30.
2. The [pointwise transfer](UniformTransfer.lean#L54-L71) converts one preliminary problem into ordinary prime selection. P.M00169 lines 23–49 apply the preliminary estimate at height $4kJ$ with $M$ multiplied by all the factor values. This makes each such value a divisor of the integer avoided by $q$. The construction in P.M44798 lines 8–85 introduces four auxiliary coordinates and two relations per stage and factor, plus one homogenizing coordinate overall.

The [pointwise argument](UniformTransfer/Pointwise.md) proves the `bridge` hypothesis of the [assembly theorem](LocalAssembly.lean#L20-L26). The [combined reduction](../RationalAbc.lean#L306-L310) applies it directly. The proof uses the [factorial grid](Elimination/Assembly.lean#L80) and the [recursive grid](RecursiveGrid/Assembly.lean#L104). The [sampled rule theorem](../RationalAbc.lean#L315-L318) supplies the length bound from the [same samples](LocalEstimate/LengthBridge.lean#L98-L126) that the open rule estimate must produce.

### How the preliminary estimate breaks down

The argument uses two primes. The first one fixes a system of representatives. After the local construction chooses the second prime, a single test polynomial must handle every allowed factor and copy. The following steps explain where uniformity is needed.

1. [Count the tests and choose the thresholds](PreliminarySelection.md). The bounds must hold independently of the finite index sets.
2. [Fix the data before choosing the numerators](FixedReduction.md). The height and separation estimates survive each allowable choice of representatives.
3. [Reduce terminal vanishing to a product](TerminalReduction.md). The [product argument](ProductExtension.md) tracks weight as the stages accumulate.
4. [Transfer relations, factors and copies](FullTransfers.md). The two grid extensions enter here.
5. [Rescale the local estimates](RuleRescaling.md). Both estimates have to use the same lengths. The [assembly theorem](LocalAssembly.lean#L20-L26) lists the exact remaining hypotheses.

## Count first, then raise the thresholds

Let $a>0$ bound the three original cardinalities. The enlarged sets of variables and relations have sizes

$$
|\iota|+1+4s|\varphi|\quad\text{and}\quad|\kappa|+2s|\varphi|.
$$

Both fit under $a'=(4s+2)a$, as does $|\varphi|$. The [cardinality estimates](UniformTransfer.lean#L73-L105) also give $a',n,s\le k'=1000k^8$ from the original size conditions. Keeping $a'$ separate from $k'$ matters because the preliminary bound $B$ has no assumed monotonicity in its arguments.

Take $b=B(a',s,n,k')$ for both preliminary thresholds. The transfer returns the pair

$$
\left(\max(b,H),b+1\right),\qquad H=\left(10^4 k^8(b+1)\right)^2.
$$

Since $k\ge 1$, we have $H\ge b+1$. Both thresholds can therefore be raised to $H$. This is exactly [the outer square](Height.lean#L21-L23). The [specialization](UniformTransfer.lean#L107-L132) takes $B$ to be the amplified and scaled [explicit growth function](Height.lean#L30-L36).

## Following the proof upstream

P.M51623 lines 32–33 isolate this bound. Lines 25–30 use it through P.M95433 lines 14–27. The [integration](../Integration/UniformSelection.lean#L22-L49) implements P.M12451 lines 25–28 using the standalone selection argument. Here is where their proofs live.

| Step | Project 11 source | Standalone status |
| --- | --- | --- |
| Choose the scale | P.M74499 lines 6–67 | [Proved](Growth.lean#L23-L92) |
| Realize the prescribed sizes from lifts, then obtain the selection rule | P.M77876 lines 45–60 and P.M35315 lines 10–41 | Follow the [size construction](SizeConstruction.md), then [selection from its witness](WitnessSelection.md). The [integer frame](IntegerSupply.md) lists the arithmetic assumptions. [Integration assembles the lift family](../Integration/Lifts.lean#L165-L207) from P.M98521 lines 65–84. |
| Combine the rule with the auxiliary estimate | P.M56765 lines 104–147 | [The rescaling](RuleRescaling.md) takes a local length estimate and a raw rule estimate on the same model. [Integration assembles the local estimate](../Integration/LocalEstimate.lean#L69-L79) from P.M02305 lines 28–31 and [transports the raw rules](../Integration/RawRules.lean) for the same lengths. |
| Obtain the uniform preliminary bound | P.M86123 lines 220–249 | The [fixed-system argument](FullTransfers.md) needs the preceding result and two grid extensions. The [recursive proof](RecursiveGrid/Assembly.lean#L104) supplies P.M81580 line 111. The [factorial version](Elimination/Assembly.lean#L80) is the first projection of P.M85002 lines 32–40. |
| Convert one enlarged problem | P.M00169 lines 23–49 | [Proved](UniformTransfer/Assembly.lean) on the [extended system](UniformTransfer/ExtendedSystem.lean) of P.M44798 lines 8–85. The [translated proof](UniformTransfer/Pointwise.lean) uses four estimates, each proved: the [preliminary data](UniformTransfer/InputBounds.lean) (P.M14996 lines 8–83 and 100–206), the [admissible exponents](UniformTransfer/PointAdmissible.lean) (P.M65297 lines 9–333), the [extended relations](UniformTransfer/Relations.lean) (P.M21381 lines 7–286; lines 289–293 are in `Pointwise.lean`) and the [descent of vanishing](UniformTransfer/Descent.lean) (P.M20350 lines 12–52). The descent uses the [stage lift](UniformTransfer/StageLift.lean) of P.M39741 and the [substitution descent](UniformTransfer/SubstitutionDescent.lean) of P.M69435, with supporting lemmas from P.M05615, P.M35618, P.M35661, P.M42359, P.M46574, P.M51259, P.M51915, P.M67371, P.M76538, P.M86572 and P.M93719. The substitution data are P.M69338. The stage increment is [`newStage`](TerminalReduction.lean#L53-L61), P.M87160 lines 32–40. |
| Pass to the common bound | P.M14996 lines 85–98 and P.M00169 lines 8–21 and 51–61 | Proved from the two inputs above. |

The [integration](../Integration/UniformSelection.lean) applies the pointwise proof to the original uniform bound and uses upstream proofs for steps still open in this standalone argument. The renamed library includes the source of those steps.
