module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Function.Basic

public section

/-!
# Greedy coloring for a finite collection of permutations

Join two distinct points if one is the image of the other under a
permutation in the collection. When coloring a new vertex, only its
already-colored outgoing and incoming neighbors can rule out a color.
There are at most two such neighbors per permutation. The proof
changes one color at a time and verifies the old, outgoing and incoming
edges separately.

Source: Levent Alpöge, Anonymous and Claude, project-03 copy,
Q.M05996 lines 30–48 (`w300727`). The reversible reading is
`Edition/Q/AdditionalResults/P/PermutationLiftsAndCountingEstimates.lean`,
lines 35–53 (`FiniteConstructions.exists_balanced_pair_coloring`).
-/

namespace PermutationColoringTeaching

open Finset

/-- At most one color per neighbor label is excluded, and labels of
unvisited neighbors exclude none. -/
private theorem colorMissingOnVisitedNeighbors {X Labels C : Type}
    [Fintype Labels] [Fintype C] (enough : Fintype.card Labels < Fintype.card C)
    (visited : Finset X) (neighbor : Labels → X) (color : X → C) :
    ∃ fresh, ∀ label, neighbor label ∈ visited → color (neighbor label) ≠ fresh := by
  classical
  let visitedLabels : Finset Labels := univ.filter (fun label => neighbor label ∈ visited)
  let forbidden := visitedLabels.image (fun label => color (neighbor label))
  have forbiddenCardLe : forbidden.card ≤ Fintype.card Labels := calc
    _ ≤ visitedLabels.card := card_image_le
    _ ≤ (univ : Finset Labels).card := card_filter_le _ _
    _ = _ := card_univ
  have fewerColors : forbidden.card < (univ : Finset C).card := by
    simpa only [card_univ] using forbiddenCardLe.trans_lt enough
  obtain ⟨fresh, -, unused⟩ := exists_mem_notMem_of_card_lt_card fewerColors
  refine ⟨fresh, fun label colored same => unused ?_⟩
  exact mem_image.mpr ⟨label, mem_filter.mpr ⟨mem_univ _, colored⟩, same⟩

-- Project 03 copy · Q.M05996 · lines 30–48 · w300727 · adapted
/-- Move edges of finitely many permutations admit a coloring with
any color set of size greater than twice the number of permutations. -/
theorem properlyColorPermutationMoves {D X : Type} [Fintype D] [Fintype X]
    {C : Type} [Fintype C] (enoughColors : 2 * Fintype.card D < Fintype.card C)
    (π : D → Equiv.Perm X) :
    ∃ color : X → C, ∀ k x, π k x ≠ x → color (π k x) ≠ color x := by
  classical
  have enoughLabels : Fintype.card (D ⊕ D) < Fintype.card C := by
    rw [Fintype.card_sum]
    omega
  have existsPartial : ∀ visited : Finset X, ∃ color : X → C, ∀ k source,
      source ∈ visited → π k source ∈ visited → π k source ≠ source →
      color (π k source) ≠ color source := by
    intro visited
    induction visited using Finset.induction_on with
    | empty =>
      have colorExists : Nonempty C := Fintype.card_pos_iff.mp (by omega)
      exact ⟨fun _ => Classical.choice colorExists, by simp⟩
    | insert vertex visited _ ih =>
      obtain ⟨oldColor, properOnOld⟩ := ih
      let neighbor : D ⊕ D → X := Sum.elim (fun k => π k vertex) (fun k => (π k).symm vertex)
      obtain ⟨fresh, avoids⟩ := colorMissingOnVisitedNeighbors enoughLabels visited neighbor oldColor
      refine ⟨Function.update oldColor vertex fresh, ?_⟩
      intro k source sourceVisited targetVisited changesPoint
      by_cases startsNew : source = vertex
      · -- An outgoing edge: the target is old and forbids its color.
        subst source
        have targetOld := (mem_insert.mp targetVisited).resolve_left changesPoint
        simpa [neighbor, Function.update_apply, changesPoint] using
          avoids (Sum.inl k) targetOld
      · have sourceOld := (mem_insert.mp sourceVisited).resolve_left startsNew
        by_cases endsNew : π k source = vertex
        · -- An incoming edge: the inverse permutation identifies its old source.
          have inverseTarget : (π k).symm vertex = source := by
            rw [← endsNew, Equiv.symm_apply_apply]
          have incomingOld : neighbor (Sum.inr k) ∈ visited := by
            simpa [neighbor, inverseTarget] using sourceOld
          have sourceColor : oldColor source ≠ fresh := by
            simpa [neighbor, inverseTarget] using avoids (Sum.inr k) incomingOld
          simpa [Function.update_apply, startsNew, endsNew] using sourceColor.symm
        · -- Otherwise neither endpoint changed color.
          have targetOld := (mem_insert.mp targetVisited).resolve_left endsNew
          simpa [Function.update_apply, startsNew, endsNew] using
            properOnOld k source sourceOld targetOld changesPoint
  obtain ⟨color, properEverywhere⟩ := existsPartial univ
  exact ⟨color, fun k source changesPoint =>
    properEverywhere k source (mem_univ _) (mem_univ _) changesPoint⟩

end PermutationColoringTeaching
