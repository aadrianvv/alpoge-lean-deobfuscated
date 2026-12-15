import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

/-!
# Stop at a smallest subset that crosses the target

Among the subsets whose weight sum reaches `T`, choose one of minimum
cardinality. If it is nonempty, removing any one element falls below
`T`. The removed weight is at most `L`, so the remaining sum stays at
least `T - L`. If it is empty, the target was already zero.

No lower bound on the weights is required. The source uses this step
with prime logarithms to trim each of several disjoint prime blocks.

Source: P.M58324:45–54 (projects 06 and 13).
-/

open scoped BigOperators

namespace PrimeBlockTeaching

/-- Some subset has total weight in the closed interval `[T-L, T]`. -/
theorem existsSubsetNearTarget {α : Type*} [DecidableEq α] (f : α → ℝ)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) :
    ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  classical
  let reaching := S.powerset.filter fun A => T ≤ ∑ a ∈ A, f a
  have someReaching : reaching.Nonempty := ⟨S, by simp [reaching, hS]⟩
  obtain ⟨U, hU, minCardinality⟩ :=
    Finset.exists_min_image reaching Finset.card someReaching
  obtain ⟨uInPowerset, uReaches⟩ := Finset.mem_filter.mp hU
  have uSubset : U ⊆ S := Finset.mem_powerset.mp uInPowerset
  by_cases uEmpty : U = ∅
  · have targetZero : T = 0 := le_antisymm (by simpa [uEmpty] using uReaches) hT
    exact ⟨∅, Finset.empty_subset _, by simpa [targetZero] using neg_nonpos.mpr hL,
      by simp [targetZero]⟩
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr uEmpty
    let B := U.erase a
    have bSubset : B ⊆ S := (Finset.erase_subset a U).trans uSubset
    have bSmaller : B.card < U.card := Finset.card_lt_card (Finset.erase_ssubset ha)
    have bBelow : (∑ x ∈ B, f x) < T := by
      apply lt_of_not_ge
      intro bReaches
      have bCandidate : B ∈ reaching :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr bSubset, bReaches⟩
      exact bSmaller.not_ge (minCardinality B bCandidate)
    refine ⟨B, bSubset, (sub_le_iff_le_add).mpr ?_, bBelow.le⟩
    calc
      T ≤ ∑ x ∈ U, f x := uReaches
      _ = (∑ x ∈ B, f x) + f a := (Finset.sum_erase_add U f ha).symm
      _ ≤ (∑ x ∈ B, f x) + L := add_le_add le_rfl (hf a (uSubset ha))

end PrimeBlockTeaching
