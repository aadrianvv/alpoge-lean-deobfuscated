# Why an optimal subset has an ambient witness

Write $r(Z)=X\cap\tau^{-1}(Z)$. The theorem starts with two families of
closed sets, not a claim that $\tau$ is a topological embedding.
It assumes that restriction carries closed sets to closed sets, that
source closed sets lift to ambient closed subsets of $S$, and that
restriction reflects the stipulated closed inclusions.

## Follow the comparison in three steps

1. **Keep the same irreducible chains.** Restriction preserves
   irreducibility: lift a proposed closed cover and reflect its inclusion
   to the ambient space. In the other direction, a lift of an irreducible
   source set is irreducible by restricting a proposed ambient cover.
   Strict inclusion of closed sets inside $S$ can be read in either
   space. Thus every admissible finite chain lifts, and every such
   ambient chain restricts. The two sets of admissible chain lengths,
   and hence their suprema, agree.
2. **Keep the same least dimension.** For an irreducible $W\subseteq S$,
   take its **least** ambient special superset $T$. Since $S$ is special,
   leastness gives $T\subseteq S$. Its restriction is then an eligible
   source special superset. Every other source candidate comes from an
   ambient special superset of $W$ by inclusion reflection, so its
   dimension cannot be smaller than that of $T$ by the assumed dimension
   monotonicity. Both minimum dimensions are therefore $\dim T$. The
   decisive equality is
   $$
     \operatorname{defect}_{\mathrm{source}}(r(W))
     =\dim T-\dim W
     =\operatorname{defect}_{\mathrm{ambient}}(W).
   $$
3. **Test a strict enlargement.** If the source subset is optimal,
   lift it to $W$. Every strict irreducible enlargement of $W$ inside
   $V$ restricts to a strict enlargement of $r(W)$ inside $r(V)$.
   Apply source optimality and use the defect equality for both sets.
   Thus the original source subset is the restriction of an ambient
   optimal subset.

No assumption about finiteness of the set of optimal subsets is added.
This is the inclusion used before a separate finite-image count; it
does not by itself prove a counting bound or the Zilber–Pink statement.

## Source and replay

This proof adapts Alpöge, Anonymous and Claude's
[project-zilber-pink P.M73714:39–80 (`v939934`)](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M73714.lean#L39-L80)
([Reading Edition, `first_joint_of_inputs`, lines 44–85](../../Edition/P/SpecialPoints/O/OptimalSubvarietyPullbackTransfer.lean#L44-L85)).
The five definitions at archive lines 30–37 (Edition 35–42) are retained.
The preceding rank/cardinality lemma is not part of this chapter.

The transfer is used at
[P.M85025:85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M85025.lean#L85)
and in the actual finite-image argument at
[P.M96544:167–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M96544.lean#L167-L173)
([Reading Edition, lines 173–179](../../Edition/P/SpecialPoints/D/DefinableSetsAndOrbitClosures.lean#L173-L179)).

[Check.lean](Check.lean) checks the full original type by kernel
reflexivity, the exact declaration owners and binders, and the proof's
use of chain transport and the least special superset. Of that source
module's declarations, the proof uses only its five definitions,
not either theorem.

~~~sh
lake env python3 scripts/check_examples.py Notes/OptimalDefectPullback
~~~
