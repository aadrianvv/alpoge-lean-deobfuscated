module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Pi.Interval
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose

public section

/-!
# Coprime residue boxes split by a coordinatewise CRT bijection

Reduction modulo `a` and `b` sends a residue vector modulo `a*b` to a
pair of residue vectors. Conversely, combine each pair of coordinates
using the canonical natural-number CRT representative below `a*b`.
The filters on the two smaller boxes therefore become one product
filter on the larger box.

Source: Levent Alpöge, Anonymous and Claude, project-05, P.M19267,
lines 33–61 (`w288985`). The reversible reading is
`Edition/P/Consequences/C/ChineseRemainderPowerFreeCubeCounts.lean`,
lines 38–66 (`card_residue_cube_coprime_product`).
This is the two-modulus counting step, not the later prime-power sieve.
-/

namespace PowerFreeSieveTeaching

open Finset

private theorem memResidueBoxIff {n q : ℕ} {x : Fin n → ℤ} :
    x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) ↔
      ∀ i, 0 ≤ x i ∧ x i < (q : ℤ) := by
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · intro inBox i
    exact ⟨inBox.1 i, by have upper := inBox.2 i; omega⟩
  · intro bounds
    exact ⟨fun i => (bounds i).1, fun i => by have upper := (bounds i).2; omega⟩

private theorem remaindersInBox {n q : ℕ} (qPositive : 0 < q) (x : Fin n → ℤ) :
    (fun i => x i % (q : ℤ)) ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) := by
  have positive : (0 : ℤ) < q := by exact_mod_cast qPositive
  exact memResidueBoxIff.mpr fun i =>
    ⟨Int.emod_nonneg _ positive.ne', Int.emod_lt_of_pos _ positive⟩

/-- The canonical CRT integer representative lies in the product interval. -/
private theorem canonicalCRTLift {a b : ℕ} (aPositive : 0 < a) (bPositive : 0 < b)
    (coprime : a.Coprime b) {left right : ℤ}
    (leftInBox : 0 ≤ left ∧ left < (a : ℤ)) (rightInBox : 0 ≤ right ∧ right < (b : ℤ)) :
    ∃ z : ℤ, (0 ≤ z ∧ z < ((a * b : ℕ) : ℤ)) ∧ z % (a : ℤ) = left ∧ z % (b : ℤ) = right := by
  let z := Nat.chineseRemainder coprime left.toNat right.toNat
  have belowProduct : (z : ℕ) < a * b :=
    Nat.chineseRemainder_lt_mul coprime left.toNat right.toNat aPositive.ne' bPositive.ne'
  have leftCongruence : ((z : ℕ) : ℤ) ≡ (left.toNat : ℤ) [ZMOD a] :=
    Int.natCast_modEq_iff.mpr z.property.1
  have rightCongruence : ((z : ℕ) : ℤ) ≡ (right.toNat : ℤ) [ZMOD b] :=
    Int.natCast_modEq_iff.mpr z.property.2
  rw [Int.toNat_of_nonneg leftInBox.1] at leftCongruence
  rw [Int.toNat_of_nonneg rightInBox.1] at rightCongruence
  refine ⟨(z : ℕ), ⟨Int.natCast_nonneg _, ?_⟩, ?_, ?_⟩
  · exact_mod_cast belowProduct
  · exact leftCongruence.eq.trans (Int.emod_eq_of_lt leftInBox.1 leftInBox.2)
  · exact rightCongruence.eq.trans (Int.emod_eq_of_lt rightInBox.1 rightInBox.2)

private theorem canonicalResidueUnique {a b : ℕ} (coprime : a.Coprime b) {x y : ℤ}
    (xInBox : 0 ≤ x ∧ x < ((a * b : ℕ) : ℤ)) (yInBox : 0 ≤ y ∧ y < ((a * b : ℕ) : ℤ))
    (sameA : x ≡ y [ZMOD a]) (sameB : x ≡ y [ZMOD b]) : x = y := by
  have differenceDivisible : ((a * b : ℕ) : ℤ) ∣ y - x := by
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr coprime).mul_dvd sameA.dvd sameB.dvd
  have sameProduct : x ≡ y [ZMOD ((a * b : ℕ) : ℤ)] :=
    Int.modEq_iff_dvd.mpr differenceDivisible
  exact (Int.emod_eq_of_lt xInBox.1 xInBox.2).symm.trans
    (sameProduct.eq.trans (Int.emod_eq_of_lt yInBox.1 yInBox.2))

-- Project 05 · P.M19267 · lines 33–61 · w288985 · adapted
/-- The count with two local filters factors via the coordinatewise CRT bijection. -/
theorem cardCoprimeResidueBoxProduct {n a b : ℕ} (aPositive : 0 < a) (bPositive : 0 < b)
    (coprime : a.Coprime b) (A B : (Fin n → ℤ) → Prop) [DecidablePred A] [DecidablePred B] :
    #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((a * b : ℕ) : ℤ) - 1) |
        A (fun i => x i % (a : ℤ)) ∧ B (fun i => x i % (b : ℤ))} =
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (a : ℤ) - 1) | A x} *
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (b : ℤ) - 1) | B x} := by
  let split (x : Fin n → ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
    (fun i => x i % (a : ℤ), fun i => x i % (b : ℤ))
  rw [← card_product]
  refine card_bij (fun x _ => split x) ?_ ?_ ?_
  · intro x inSource
    obtain ⟨-, firstFilter, secondFilter⟩ := mem_filter.mp inSource
    exact mem_product.mpr ⟨mem_filter.mpr ⟨remaindersInBox aPositive x, firstFilter⟩,
      mem_filter.mpr ⟨remaindersInBox bPositive x, secondFilter⟩⟩
  · intro x xMember y yMember sameResidues
    have xBounds := memResidueBoxIff.mp (mem_filter.mp xMember).1
    have yBounds := memResidueBoxIff.mp (mem_filter.mp yMember).1
    funext i
    exact canonicalResidueUnique coprime (xBounds i) (yBounds i)
      (congrFun (congrArg Prod.fst sameResidues) i) (congrFun (congrArg Prod.snd sameResidues) i)
  · intro pair inProduct
    obtain ⟨leftMember, rightMember⟩ := mem_product.mp inProduct
    obtain ⟨leftBounds, leftFilter⟩ := mem_filter.mp leftMember
    obtain ⟨rightBounds, rightFilter⟩ := mem_filter.mp rightMember
    -- Lift each coordinate to its unique residue modulo a*b.
    choose coord bounds leftEq rightEq using fun i =>
      canonicalCRTLift aPositive bPositive coprime
        (memResidueBoxIff.mp leftBounds i) (memResidueBoxIff.mp rightBounds i)
    have splitEq : split coord = pair := Prod.ext (funext leftEq) (funext rightEq)
    refine ⟨coord, mem_filter.mpr ⟨memResidueBoxIff.mpr bounds, ?_⟩, splitEq⟩
    change A (split coord).1 ∧ B (split coord).2
    simpa only [splitEq] using And.intro leftFilter rightFilter

end PowerFreeSieveTeaching
