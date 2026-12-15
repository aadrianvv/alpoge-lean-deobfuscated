import P.Consequences.V.ValuationSubgroupsAndResidues
import ErdosSzemeredi.ConditionalCopyMarginals
import ErdosSzemeredi.ConditionalCopyHalfDensity

/-!
For a stuck sum-product state, the two conditional copies are separated with
mass greater than κ. Requiring a large product fibre of the first copy
still leaves mass at least κ/4: bad first rows cost less than κ/2, and
at least half the tags of every remaining first row are admissible.
-/

namespace ErdosSzemerediTeaching

open Finset NumberField IsDedekindDomain
open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ValuationSubgroups (valuationSubgroup)
open scoped Classical BigOperators

noncomputable section

-- Project 03 · P.M43052 · lines 16–35 · adapted
private theorem uniform_is_probability {Ω : Type} {s : Finset Ω} (nonempty : s.Nonempty) :
    (FiniteDistribution.uniform2 s).IsProbability := by
  refine ⟨fun _ => by simp [FiniteDistribution.uniform2], ?_⟩
  have countNeZero : (s.card : ℝ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  simp [FiniteDistribution.uniform2, countNeZero]

private theorem event_mono_on_support {Ω : Type} (law : FiniteDistribution Ω)
    (weightsNonneg : ∀ atom, 0 ≤ law.w atom) {event larger : Ω → Prop}
    (included : ∀ atom ∈ law.supp, event atom → larger atom) :
    law.hProb2 event ≤ law.hProb2 larger := by
  unfold FiniteDistribution.hProb2
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun atom _ _ => weightsNonneg atom
  intro atom inEvent
  obtain ⟨inSupport, inEvent⟩ := Finset.mem_filter.mp inEvent
  exact Finset.mem_filter.mpr ⟨inSupport, included atom inSupport inEvent⟩

private theorem copy_weights_nonneg {Ω Key : Type} (law : FiniteDistribution Ω)
    (probability : law.IsProbability) (key : Ω → Key) (pair : Ω × Ω) :
    0 ≤ (law.copyFiltration key).w pair :=
  div_nonneg (mul_nonneg (probability.1 _) (probability.1 _))
    (Finset.sum_nonneg fun atom _ => probability.1 atom)

-- Project 03 · P.M44599 · lines 17–24 · adapted
private theorem split_event_bound {Ω : Type} (law : FiniteDistribution Ω)
    (weightsNonneg : ∀ atom, 0 ≤ law.w atom) (event good : Ω → Prop) :
    law.hProb2 event ≤ law.hProb2 (fun atom => event atom ∧ good atom) +
      law.hProb2 (fun atom => ¬ good atom) := by
  have partition :
      law.hProb2 event = law.hProb2 (fun atom => event atom ∧ good atom) +
        law.hProb2 (fun atom => event atom ∧ ¬ good atom) := by
    unfold FiniteDistribution.hProb2
    rw [← Finset.sum_filter_add_sum_filter_not (law.supp.filter event) good,
      Finset.filter_filter, Finset.filter_filter]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr (by ext atom; simp only [Finset.mem_filter]) (fun _ _ => rfl)
  exact partition.le.trans (add_le_add le_rfl
    (event_mono_on_support law weightsNonneg fun _ _ inBadEvent => inBadEvent.2))

-- Project 03 · P.M44599 · lines 26–39 · adapted
/-- Each selected first row has the same number of possible tails. -/
private theorem uniform_triple_first_probability {Ω : Type}
    (first middle last rows : Finset Ω) (rowsInFirst : rows ⊆ first)
    (middleNonempty : middle.Nonempty) (lastNonempty : last.Nonempty) :
    (FiniteDistribution.uniform2 (first ×ˢ middle ×ˢ last)).hProb2
      (fun triple => triple.1 ∈ rows) = (rows.card : ℝ) / first.card := by
  let tails := middle ×ˢ last
  have tailsCountNeZero : (tails.card : ℝ) ≠ 0 := by
    exact_mod_cast (middleNonempty.product lastNonempty).card_pos.ne'
  calc
    _ = ∑ _triple ∈ rows ×ˢ tails, (1 : ℝ) / (first ×ˢ tails).card := by
      unfold FiniteDistribution.hProb2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext triple
      simp only [FiniteDistribution.uniform2, Finset.mem_filter, tails, Finset.mem_product]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨rowsInFirst h.1, h.2⟩, h.1⟩⟩
    _ = ((rows ×ˢ tails).card : ℝ) / (first ×ˢ tails).card := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ = _ := by
      rw [Finset.card_product (s := rows) (t := tails),
        Finset.card_product (s := first) (t := tails)]
      push_cast
      exact mul_div_mul_right _ _ tailsCountNeZero

variable {K : Type} [Field K] [NumberField K]

-- Project 03 · P.M44599 · lines 41–60 · adapted
/-- Outside the bad locus, cancel the nonempty middle-coordinate count
to see that at least half the last-coordinate tags have a large fibre. -/
private theorem at_least_half_large_fibre_tags {B C : Finset K} {state : SumProductState K}
    (threshold : ℕ) (middleNonempty : B.Nonempty) {a : K}
    (outsideBadLocus : a ∉ state.badLocus B C threshold) (inFirst : a ∈ state.A') :
    (C.card : ℝ) ≤ 2 * (C.filter fun c => threshold ≤ state.hRep4 C a c).card := by
  let small := C.filter fun c => state.hRep4 C a c < threshold
  have filteredSupport : ((B ×ˢ C).filter fun pair => state.hRep4 C a pair.2 < threshold) =
      B ×ˢ small := by
    ext pair
    simp [small, and_assoc]
  have notBad : ¬ B.card * C.card ≤ 2 * (B.card * small.card) := by
    intro inequality
    apply outsideBadLocus
    refine Finset.mem_filter.mpr ⟨inFirst, ?_⟩
    rwa [filteredSupport, Finset.card_product]
  have smallStrict : 2 * small.card < C.card := by
    apply (Nat.mul_lt_mul_left middleNonempty.card_pos).mp
    simpa [Nat.mul_left_comm, Nat.mul_assoc] using (lt_of_not_ge notBad)
  have splitCount := Finset.card_filter_add_card_filter_not
    (s := C) (fun c => state.hRep4 C a c < threshold)
  have complementaryTags :
      (C.filter fun c => ¬ state.hRep4 C a c < threshold) =
        C.filter fun c => threshold ≤ state.hRep4 C a c := by
    ext c
    simp
  rw [complementaryTags] at splitCount
  change small.card + _ = _ at splitCount
  have enoughTags : C.card ≤ 2 * (C.filter fun c => threshold ≤ state.hRep4 C a c).card := by
    omega
  exact_mod_cast enoughTags

-- Project 03 · P.M44599 · lines 62–92 · adapted
theorem coupledSeparationWithLargeFibre {ε κ : ℝ} {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {state : SumProductState K}
    (middleNonempty : B.Nonempty) (lastNonempty : C.Nonempty)
    (stuck : state.IsStuck P A B C ε κ R₀) (q : HeightOneSpectrum (𝓞 K)) (depth : ℤ)
    (separationMass : κ <
      ((state.extendedGroupLaw B C).copyFiltration
        fun triple => (triple.1 + triple.2.1, localBallFamily P state.n triple.1)).hProb2
        (fun pair => pair.1.1 - pair.2.1 ∉ valuationSubgroup q depth)) :
    κ / 4 ≤ ((state.extendedGroupLaw B C).copyFiltration
      fun triple => (triple.1 + triple.2.1, localBallFamily P state.n triple.1)).hProb2
      (fun pair => pair.1.1 - pair.2.1 ∉ valuationSubgroup q depth ∧
        R₀ ≤ state.hRep4 C pair.1.1 pair.1.2.2) := by
  let law := state.extendedGroupLaw B C
  let copyKey : K × K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun triple => (triple.1 + triple.2.1, localBallFamily P state.n triple.1)
  let copies := law.copyFiltration copyKey
  let badRows := state.badLocus B C R₀
  let goodRow (a : K) : Prop := a ∈ state.A' ∧ a ∉ badRows
  let separated (pair : (K × K × K) × (K × K × K)) : Prop :=
    pair.1.1 - pair.2.1 ∉ valuationSubgroup q depth
  let largeFibre (a c : K) : Prop := R₀ ≤ state.hRep4 C a c

  have firstNonempty := stuck.1.2.1
  have lawIsProbability : law.IsProbability :=
    uniform_is_probability (firstNonempty.product (middleNonempty.product lastNonempty))
  have tagsHalfDense (a : K) (isGood : goodRow a) :
      (C.card : ℝ) ≤ 2 * (C.filter (largeFibre a)).card :=
    at_least_half_large_fibre_tags R₀ middleNonempty isGood.2 isGood.1

  -- On good rows, retaining large fibres costs at most a factor of two.
  have keepHalf : copies.hProb2 (fun pair => separated pair ∧ goodRow pair.1.1) ≤
      2 * copies.hProb2 (fun pair => separated pair ∧ largeFibre pair.1.1 pair.1.2.2) :=
    copyProbabilityLeTwiceOfHalfDenseTags state.A' B C
      (fun pair : K × K => (pair.1 + pair.2, localBallFamily P state.n pair.1))
      (fun a _ a' _ => a - a' ∉ valuationSubgroup q depth)
      largeFibre goodRow (fun a isGood => by
        convert tagsHalfDense a isGood using 4
        ext tag
        simp only [Finset.mem_filter])

  -- The merged marginal proof reduces the discarded coupled mass to a row count.
  have badMass : copies.hProb2 (fun pair => ¬ goodRow pair.1.1) =
      (badRows.card : ℝ) / state.A'.card := by
    change (law.copyFiltration copyKey).hProb2 (fun pair => ¬ goodRow pair.1.1) = _
    rw [firstMarginalOfConditionalCopies law copyKey lawIsProbability
      (fun triple => ¬ goodRow triple.1)]
    have rowCondition : law.hProb2 (fun triple => ¬ goodRow triple.1) =
        law.hProb2 (fun triple => triple.1 ∈ badRows) := by
      unfold FiniteDistribution.hProb2
      congr 1
      ext triple
      simp only [Finset.mem_filter]
      refine and_congr_right fun inSupport => ?_
      have inFirst : triple.1 ∈ state.A' := (Finset.mem_product.mp inSupport).1
      simp [goodRow, inFirst]
    rw [rowCondition]
    exact uniform_triple_first_probability state.A' B C badRows (Finset.filter_subset _ _)
      middleNonempty lastNonempty
  have badMassSmall : copies.hProb2 (fun pair => ¬ goodRow pair.1.1) < κ / 2 := by
    rw [badMass, div_lt_iff₀ (by exact_mod_cast firstNonempty.card_pos)]
    exact stuck.2.2.1

  have splitSeparation := split_event_bound copies (copy_weights_nonneg law lawIsProbability copyKey)
    separated (fun pair => goodRow pair.1.1)
  change κ < copies.hProb2 separated at separationMass
  change κ / 4 ≤ copies.hProb2 (fun pair => separated pair ∧ largeFibre pair.1.1 pair.1.2.2)
  linarith only [separationMass, splitSeparation, badMassSmall, keepHalf]

end

end ErdosSzemerediTeaching
