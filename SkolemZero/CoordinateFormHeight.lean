import P.Roth.E.ExponentialZeroHeightBoundParameters
import P.Roth.A.ApproximationFormProductIdentity

/-!
# Keeping one coordinate cannot increase form height

The local norm of a form is the supremum of its coordinate values after
prepending `1`. Selecting coordinates, while also keeping that initial
`1`, cannot increase this supremum. The existing place-to-global
comparison then gives the same inequality for form height.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2 NumberField

/-- At the head, the selected vector reads position zero of the full
augmented vector. At each tail position, it reads the selected successor. -/
private theorem supOfAugmentedSelectionLe {K : Type} [One K] (observe : K → ℝ)
    {m n : ℕ} (full : Fin n → K) (select : Fin m → Fin n) :
    (⨆ i : Fin (m + 1), observe ((Fin.cons 1 (full ∘ select) : Fin (m + 1) → K) i)) ≤
      ⨆ j : Fin (n + 1), observe ((Fin.cons 1 full : Fin (n + 1) → K) j) := by
  let keep : Fin (m + 1) → Fin (n + 1) := Fin.cons 0 (fun i => (select i).succ)
  have readSelected (slot : Fin (m + 1)) :
      (Fin.cons 1 (full ∘ select) : Fin (m + 1) → K) slot =
        (Fin.cons 1 full : Fin (n + 1) → K) (keep slot) := by
    refine Fin.cases ?_ (fun _ => ?_) slot <;> simp [keep, Function.comp_apply]
  have bounded := (Set.finite_range fun j : Fin (n + 1) =>
    observe ((Fin.cons 1 full : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun slot => ?_
  rw [readSelected]
  exact le_ciSup bounded (keep slot)

-- Project 03 · P.M98213 · lines 13–21 · w446737 · adapted
private theorem supOfSingleCoordinateLe {K : Type} [Field K] (observe : K → ℝ)
    {n : ℕ} (coordinates : Fin n → K) (coordinate : Fin n) :
    (⨆ slot : Fin (1 + 1), observe ((Fin.cons 1 ![coordinates coordinate] : Fin (1 + 1) → K) slot)) ≤
      ⨆ slot : Fin (n + 1), observe ((Fin.cons 1 coordinates : Fin (n + 1) → K) slot) := by
  let select : Fin 1 → Fin n := fun _ => coordinate
  have singletonIsSelection : (![coordinates coordinate] : Fin 1 → K) = coordinates ∘ select := by
    funext slot
    have onlySlot : slot = 0 := Subsingleton.elim _ _
    simp [onlySlot, select, Function.comp_apply]
  rw [singletonIsSelection]
  exact supOfAugmentedSelectionLe observe coordinates select

-- Project 03 · P.M98213 · lines 23–26 · w450239 · adapted
/-- Bound the form height of a chosen coordinate by the full form height. -/
theorem coordinateFormHeightLe : CoordinateFormHeightBound := by
  intro K _ _ n coordinates coordinate
  refine form_height_le_of_norm_le ![coordinates coordinate] coordinates ?_ ?_
  · intro infinitePlace
    exact supOfSingleCoordinateLe (fun value => infinitePlace value) coordinates coordinate
  · intro finitePlace
    exact supOfSingleCoordinateLe (fun value => finitePlace value) coordinates coordinate

end SkolemZeroTeaching
