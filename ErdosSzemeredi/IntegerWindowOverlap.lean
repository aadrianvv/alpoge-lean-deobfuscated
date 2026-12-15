import Mathlib.Data.Int.Interval

/-!
# How many integer windows can contain a point?

A length-`r` half-open window `(a + j, a + j + r]` contains `Z` exactly when
`Z - a - r ≤ j < Z - a`. This integer interval has `r` elements. The restriction
`j ∈ range R` only removes starting indices.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M09204` 9–19.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ErdosSzemerediTeaching

-- Project 03 · P.M09204 · lines 9–19 · v133787 · adapted
/-- A fixed point belongs to at most `width` of the windows with starts from `range numStarts`. -/
theorem integerWindowOverlapCardLe (numStarts width : ℕ) (offset point : ℤ) :
    ((Finset.range numStarts).filter (fun j : ℕ =>
      offset + (j : ℤ) < point ∧ point ≤ offset + (j : ℤ) + (width : ℤ))).card ≤ width := by
  let crossing := (Finset.range numStarts).filter (fun j : ℕ =>
    offset + (j : ℤ) < point ∧ point ≤ offset + (j : ℤ) + (width : ℤ))
  let admissibleStarts := Finset.Ico (point - offset - (width : ℤ)) (point - offset)
  have hInside : crossing.image (fun j : ℕ => (j : ℤ)) ⊆ admissibleStarts := by
    intro start hStart
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hStart
    obtain ⟨_, hOpenEnd, hClosedEnd⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hCard : admissibleStarts.card = width := by
    change (Finset.Ico (point - offset - (width : ℤ)) (point - offset)).card = width
    rw [Int.card_Ico, show (point - offset) - (point - offset - (width : ℤ)) = (width : ℤ) by omega]
    rfl
  calc
    crossing.card = (crossing.image (fun j : ℕ => (j : ℤ))).card :=
      (Finset.card_image_of_injective crossing (fun _ _ h => Int.ofNat.inj h)).symm
    _ ≤ admissibleStarts.card := Finset.card_le_card hInside
    _ = width := hCard

end ErdosSzemerediTeaching
