import P.Roth.C.CoordinateFormsLocalHeightIdentity

/-!
# An infinite-place frame that records cancellation

Ordinary coordinate forms give one copy of the relative logarithmic height
per coordinate. At the distinguished infinite place, omit a coordinate that
attains the local norm and include the sum form instead. The omitted
coordinate has zero logarithmic loss. The sum form adds exactly the
cancellation term, and every frame is still linearly independent.

The elementary frame identities, local-height normalization and number-field
product formula are retained from the Edition. The two mapped estimates
below are reproved.
-/

namespace InfinitePlaceSumFrameTeaching
open ArithmeticCore.Roth2.Subspace2 NumberField

variable {K : Type} [Field K] [NumberField K]

-- Project 03 · P.M33259 · lines 56–118 · w504821 · adapted
/-- Removing the places where all coordinates have the same norm changes
no loss. For each coordinate, its own logarithmic contribution sums to
zero by the product formula. -/
theorem coordinateLossSumsToLogHeight {m : ℕ} (entries : Fin m → K)
    (entryNonzero : ∀ j, entries j ≠ 0) (exceptional : Finset (FinitePlace K))
    (capturesUnequalValues :
      ∀ v : FinitePlace K, (∃ i j, v (entries i) ≠ v (entries j)) → v ∈ exceptional)
    (nonempty : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m,
      (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j))) +
      ∑ v ∈ exceptional, ∑ j : Fin m, Real.log (finiteNorm2 v entries / v (entries j)) =
        m * Real.log (relativeMultiplicativeHeight entries) := by
  classical
  -- Enlarge the place set only to apply the product formula to each coordinate.
  let allPlaces : Finset (FinitePlace K) := exceptional ∪ Finset.univ.biUnion fun j =>
    (show (Function.mulSupport fun v : FinitePlace K => v (entries j)).Finite from
      FinitePlace.hasFiniteMulSupport (entryNonzero j)).toFinset
  have subsetPlaces : exceptional ⊆ allPlaces := Finset.subset_union_left
  have trivialOutside (j : Fin m) (v : FinitePlace K) (outside : v ∉ allPlaces) :
      v (entries j) = 1 := by
    by_contra notOne
    exact outside (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, by simpa using notOne⟩))
  let first : Fin m := ⟨0, nonempty⟩
  have vectorNonzero : entries ≠ 0 := fun vanishes => entryNonzero first (congrFun vanishes first)
  have infinitePositive (w : InfinitePlace K) : 0 < infiniteNorm2 w entries :=
    (InfinitePlace.pos_iff.mpr (entryNonzero first)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun j => w (entries j))) first)
  have finitePositive (v : FinitePlace K) : 0 < finiteNorm2 v entries :=
    (FinitePlace.pos_iff.mpr (entryNonzero first)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun j => v (entries j))) first)
  have heightAsLogs := log_relative_height_eq_sum_log_norms entries allPlaces
    infinitePositive finitePositive (fun v outside =>
      finite_norm_eq_one_of_nonzero_coords_unit vectorNonzero v (fun j _ => trivialOutside j v outside))
  have normMatchesCoordinate (v : FinitePlace K) (ordinary : v ∉ exceptional) (j : Fin m) :
      finiteNorm2 v entries = v (entries j) := by
    have sameValues (i : Fin m) : v (entries i) = v (entries j) := by
      by_contra different
      exact ordinary (capturesUnequalValues v ⟨i, j, different⟩)
    have : Nonempty (Fin m) := ⟨j⟩
    unfold finiteNorm2
    simpa only [sameValues] using (ciSup_const (ι := Fin m) (a := v (entries j)))

  have perCoordinate (j : Fin m) :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j))) +
        ∑ v ∈ exceptional, Real.log (finiteNorm2 v entries / v (entries j)) =
          Real.log (relativeMultiplicativeHeight entries) := by
    let loss (v : FinitePlace K) := Real.log (finiteNorm2 v entries / v (entries j))
    have noExtraLoss : (∑ v ∈ allPlaces \ exceptional, loss v) = 0 := by
      refine Finset.sum_eq_zero fun v member => ?_
      dsimp only [loss]
      rw [normMatchesCoordinate v (Finset.mem_sdiff.mp member).2 j,
        div_self (FinitePlace.pos_iff.mpr (entryNonzero j)).ne', Real.log_one]
    have sameFiniteLoss : (∑ v ∈ allPlaces, loss v) = ∑ v ∈ exceptional, loss v := by
      rw [← Finset.sum_sdiff subsetPlaces, noExtraLoss, zero_add]
    have infiniteLossAsDifference :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j))) =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w entries)) -
            ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (entries j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (infinitePositive w).ne' (InfinitePlace.pos_iff.mpr (entryNonzero j)).ne', mul_sub]
    have finiteLossAsDifference :
        (∑ v ∈ allPlaces, loss v) = (∑ v ∈ allPlaces, Real.log (finiteNorm2 v entries)) -
          ∑ v ∈ allPlaces, Real.log (v (entries j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (finitePositive v).ne' (FinitePlace.pos_iff.mpr (entryNonzero j)).ne'
    have coordinateProductFormula := sum_log_places_eq_zero4 (entryNonzero j) allPlaces
      (trivialOutside j)
    change _ + (∑ v ∈ exceptional, loss v) = _
    rw [← sameFiniteLoss, infiniteLossAsDifference, finiteLossAsDifference, heightAsLogs]
    linarith only [coordinateProductFormula]
  -- Group all normalized losses by coordinate and count their identical totals.
  have swapInfinite :
      (∑ w : InfinitePlace K, ∑ j : Fin m,
        (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j))) =
        ∑ j : Fin m, ∑ w : InfinitePlace K,
          (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j)) := Finset.sum_comm
  have swapFinite :
      (∑ v ∈ exceptional, ∑ j : Fin m, Real.log (finiteNorm2 v entries / v (entries j))) =
        ∑ j : Fin m, ∑ v ∈ exceptional, Real.log (finiteNorm2 v entries / v (entries j)) := Finset.sum_comm
  rw [swapInfinite, swapFinite, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => perCoordinate j]
  simp

-- Project 03 · P.M33259 · lines 120–154 · w383989 · adapted
/-- Replace only the maximizer at the distinguished infinite place. The
resulting frame has the exact coordinate budget plus the cancellation loss. -/
theorem infinitePlaceFrameFromMaxCoordinate : infinitePlaceSumFrameBound := by
  intro K _ _ m atLeastTwo entries entryNonzero _sumNonzero exceptional capturesUnequalValues markedPlace
  classical
  have nonempty : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, nonempty⟩⟩
  obtain ⟨maxCoordinate, reachesMaximum⟩ :
      ∃ j, markedPlace (entries j) = infiniteNorm2 markedPlace entries := exists_eq_ciSup_of_finite
  let discardedAt (w : InfinitePlace K) : Fin (m + 1) := if w = markedPlace then maxCoordinate.succ else 0
  let infiniteFrame (w : InfinitePlace K) (i : Fin m) : Fin (m + 1) := (discardedAt w).succAbove i
  let finiteFrame (_ : FinitePlace K) (i : Fin m) : Fin (m + 1) := (0 : Fin (m + 1)).succAbove i
  let cancellationLoss := (markedPlace.mult : ℝ) *
    Real.log (infiniteNorm2 markedPlace entries / markedPlace (∑ j, entries j))
  refine ⟨infiniteFrame, finiteFrame,
    ⟨fun w => coordinate_forms_omit_one_indep m (discardedAt w),
      fun _ _ => coordinate_forms_omit_one_indep m 0⟩, ?_⟩
  have infiniteContribution (w : InfinitePlace K) :
      (∑ i : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm2 w entries /
        w (sumAndCoordinateForms m (infiniteFrame w i) ⬝ᵥ entries))) =
        (∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j))) +
          if w = markedPlace then cancellationLoss else 0 := by
    let loss (r : Fin (m + 1)) := (w.mult : ℝ) *
      Real.log (infiniteNorm2 w entries / w (sumAndCoordinateForms m r ⬝ᵥ entries))
    change (∑ i : Fin m, loss ((discardedAt w).succAbove i)) = _
    rw [sum_succ_above_eq_sum_succ_add loss (discardedAt w)]
    have coordinateLoss (j : Fin m) :
        loss j.succ = (w.mult : ℝ) * Real.log (infiniteNorm2 w entries / w (entries j)) := by
      simp only [loss, coordinate_form_succ_dot_eq]
    simp only [coordinateLoss]
    by_cases distinguished : w = markedPlace
    · subst w
      -- The dropped form contributes log(max/max) = 0.
      have omittedLossZero : loss maxCoordinate.succ = 0 := by
        rw [coordinateLoss, ← reachesMaximum,
          div_self ((InfinitePlace.pos_iff (w := markedPlace)).mpr (entryNonzero maxCoordinate)).ne', Real.log_one, mul_zero]
      have sumFormLoss : loss 0 = cancellationLoss := by
        simp only [loss, cancellationLoss, sum_form_dot_eq_sum]
      simp [discardedAt, omittedLossZero, sumFormLoss]
    · simp [discardedAt, distinguished]
  have finiteContribution (v : FinitePlace K) :
      (∑ i : Fin m, Real.log (finiteNorm2 v entries /
        v (sumAndCoordinateForms m (finiteFrame v i) ⬝ᵥ entries))) =
          ∑ j : Fin m, Real.log (finiteNorm2 v entries / v (entries j)) := by
    simp only [finiteFrame, Fin.succAbove_zero_apply, coordinate_form_succ_dot_eq]
  have coordinateBudget := coordinateLossSumsToLogHeight entries entryNonzero exceptional
    capturesUnequalValues nonempty
  unfold frameProximitySum absoluteLogProjectiveHeight
  simp only [infiniteContribution, finiteContribution]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ markedPlace),
    add_right_comm, coordinateBudget]
  apply le_of_eq
  dsimp only [cancellationLoss]
  ring

end InfinitePlaceSumFrameTeaching
