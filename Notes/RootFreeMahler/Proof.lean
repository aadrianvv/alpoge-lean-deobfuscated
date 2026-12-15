module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.D.DiscriminantTranslationInvariance
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Tactic.Choose

/-!
Project 05, P.M10137, lines 13–110. A root-free block gives two translates
of the same primitive polynomial. If both translates have Mahler measure
at most B, one complex root must be within B of centers more than 2B apart.
The theorem retains the source hypotheses on the growth lift and Mahler bound.
-/

@[expose] public section

namespace RootFreeMahlerTeaching

open Polynomial ArithmeticCore.V.Vojta
open ArithmeticResults ArithmeticResults.HomogeneousMap

/-- P.M10137:13–33, `w706148`. If every block contained a root, picking one
from each would give more distinct integer roots than the degree permits. -/
private theorem findRootFreeBlock {f : ℤ[X]} (fNonzero : f ≠ 0) (L : ℕ) :
    ∃ b ≤ f.natDegree, ∀ i < L, f.eval ((b * L + i : ℕ) : ℤ) ≠ 0 := by
  classical
  by_contra noFreeBlock
  have occupied (b : Fin (f.natDegree + 1)) :
      ∃ offset : ℕ, offset < L ∧ f.eval ((b.val * L + offset : ℕ) : ℤ) = 0 := by
    by_contra noRoot
    apply noFreeBlock
    refine ⟨b.val, Nat.le_of_lt_succ b.isLt, ?_⟩
    exact fun i inside zero => noRoot ⟨i, inside, zero⟩
  choose offset offsetInside offsetIsRoot using occupied
  let rootAt := fun b : Fin (f.natDegree + 1) => ((b.val * L + offset b : ℕ) : ℤ)
  have hitsRoots (b : Fin (f.natDegree + 1)) : rootAt b ∈ f.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots fNonzero).mpr (offsetIsRoot b))
  have beforeLaterBlock (b b' : Fin (f.natDegree + 1)) (earlier : b.val < b'.val) :
      b.val * L + offset b < b'.val * L + offset b' := by
    calc
      b.val * L + offset b < (b.val + 1) * L := by
        rw [add_mul, one_mul]
        exact Nat.add_lt_add_left (offsetInside b) _
      _ ≤ b'.val * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt earlier)
      _ ≤ _ := Nat.le_add_right _ _
  have rootsDistinct : Function.Injective rootAt := by
    intro b b' same
    have sameNat : b.val * L + offset b = b'.val * L + offset b' := by
      exact_mod_cast (show ((b.val * L + offset b : ℕ) : ℤ) =
        ((b'.val * L + offset b' : ℕ) : ℤ) from same)
    apply Fin.ext
    by_contra distinct
    rcases lt_or_gt_of_ne distinct with earlier | later
    · exact (ne_of_lt (beforeLaterBlock _ _ earlier)) sameNat
    · exact (ne_of_lt (beforeLaterBlock _ _ later)) sameNat.symm
  have tooManyRoots : f.natDegree + 1 ≤ f.roots.toFinset.card := by
    have injects := Finset.card_le_card_of_injOn rootAt (s := Finset.univ)
      (t := f.roots.toFinset) (fun b _ => hitsRoots b) rootsDistinct.injOn
    simpa only [Finset.card_univ, Fintype.card_fin] using injects
  have rootLimit := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
  omega

/-- P.M10137:35–40, `w801303`. Translate a common divisor back by the inverse shift. -/
private theorem primitiveAfterShift {f : ℤ[X]} (primitive : f.IsPrimitive) (shift : ℤ) :
    (taylor shift f).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at primitive ⊢
  intro d dividesShift
  apply primitive d
  simpa [taylor_taylor] using map_dvd (taylorAlgHom (-shift)) dividesShift

/-- P.M10137:42–50, `w713065`. One root contributes its own factor to the Mahler product. -/
private theorem rootNormLeMahler {q : ℂ[X]} (leadingAtLeastOne : 1 ≤ ‖q.leadingCoeff‖) {z : ℂ}
    (root : q.IsRoot z) : ‖z‖ ≤ q.mahlerMeasure := by
  have qNonzero : q ≠ 0 := by
    rintro rfl
    norm_num at leadingAtLeastOne
  have rootMem := (mem_roots qNonzero).mpr root
  calc
    ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ ≤ (q.roots.map (fun a => max 1 ‖a‖)).prod :=
      Multiset.mem_le_prod_of_one_le (fun a => le_max_left 1 ‖a‖) rootMem
    _ ≤ q.mahlerMeasure := prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff leadingAtLeastOne

/-- P.M10137:52–61, `w158286`. The polynomial budget fits inside the given lift. -/
private theorem blockBudgetFitsLift {G G' : ℕ → ℕ} (lift : Lift G G') (r : ℕ) :
    (r + 1) * (3 * G r + 1) ≤ G' r := by
  have good := lift.1
  have nextAtLeastR : r + 1 ≤ G^[1] r := good.lowerTail r
  have currentBound : G r ≤ G^[1] r := le_rfl
  have smallConstants : 3 ≤ G^[2] r :=
    (by decide : 3 ≤ 1000).trans (good.thousand_le_iterate r)
  have threeFold : 3 * G r ≤ G^[3] r :=
    good.val_prod_le_add smallConstants (good.up currentBound (by decide))
  have blockLength : 3 * G r + 1 ≤ G^[4] r :=
    good.val_add_le threeFold (good.up (i := 2) (by omega) (by decide))
  have allBlocks : (r + 1) * (3 * G r + 1) ≤ G^[5] r :=
    good.val_prod_le_add (good.up nextAtLeastR (by decide)) blockLength
  exact lift.le allBlocks (by decide)

/-- Internal cut of P.M10137:63–110. The block argument only needs this
prefix. There is no growth-lift hypothesis until the final assembly. -/
private theorem rawPrefixObstruction (G : ℕ → ℕ) (mahlerBound : RestrictedValueMahlerBound G) :
    PrimitivePowerfulValueObstruction (fun r => (r + 1) * (3 * G r + 1)) := by
  intro r p c primitive degreePos degreeBound discrNonzero
    multiplierNonzero multiplierDividesFactorial allValues
  let B := G r
  let L := 3 * B + 1
  obtain ⟨block, blockLeDegree, blockFree⟩ := findRootFreeBlock primitive.ne_zero L
  have blockLeR := blockLeDegree.trans degreeBound

  -- A translate starting at either of the two centers uses only this block.
  have rootNearShift (j : ℕ) (shiftFits : j ≤ 2 * B + 1) (z : ℂ)
      (root : (p.map (Int.castRingHom ℂ)).IsRoot z) :
      ‖z - ((block * L + j : ℕ) : ℂ)‖ ≤ B := by
    let shift : ℤ := ((block * L + j : ℕ) : ℤ)
    let q := taylor shift p
    have shiftedPrimitive : q.IsPrimitive := primitiveAfterShift primitive shift
    have shiftedDegree : q.natDegree ≤ r := by
      change (taylor shift p).natDegree ≤ r
      rwa [natDegree_taylor]
    have sameDiscr : q.discr = p.discr := by
      simpa only [q, taylor_apply] using discr_comp_add_const p shift
    have shiftedMahler : (q.map (Int.castRingHom ℂ)).mahlerMeasure ≤ B := by
      refine mahlerBound r q c shiftedPrimitive shiftedDegree (by rwa [sameDiscr])
        multiplierNonzero multiplierDividesFactorial fun i belowB => ?_
      have staysInside : j + i < L := by
        change i < B at belowB
        dsimp [L]
        omega
      have insidePrefix : block * L + (j + i) < (r + 1) * L := calc
        block * L + (j + i) < (block + 1) * L := by
          rw [add_mul, one_mul]
          exact Nat.add_lt_add_left staysInside _
        _ ≤ (r + 1) * L := Nat.mul_le_mul_right _ (Nat.add_le_add_right blockLeR 1)
      have evaluation : q.eval (i : ℤ) = p.eval ((block * L + (j + i) : ℕ) : ℤ) := by
        rw [taylor_eval]
        dsimp [shift]
        ring_nf
      have noZero := blockFree (j + i) staysInside
      have powerfulAway := (allValues _ insidePrefix).resolve_left noZero
      refine ⟨by rwa [evaluation], ?_⟩
      rw [leadingCoeff_taylor, sameDiscr, evaluation]
      exact powerfulAway

    have leadingAtLeastOne : 1 ≤ ‖(q.map (Int.castRingHom ℂ)).leadingCoeff‖ := by
      rw [leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int, eq_intCast,
        Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr shiftedPrimitive.ne_zero)
    have shiftCast : (shift : ℂ) = ((block * L + j : ℕ) : ℂ) := Int.cast_natCast _
    have translatedRoot :
        (q.map (Int.castRingHom ℂ)).IsRoot (z - ((block * L + j : ℕ) : ℂ)) := by
      rw [IsRoot.def, map_taylor, taylor_eval, eq_intCast, shiftCast, sub_add_cancel]
      exact root
    exact (rootNormLeMahler leadingAtLeastOne translatedRoot).trans shiftedMahler

  -- Both estimates concern the same root of the original polynomial.
  have complexDegreePos : 0 < (p.map (Int.castRingHom ℂ)).degree := by
    rw [degree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    exact natDegree_pos_iff_degree_pos.mp degreePos
  obtain ⟨z, root⟩ := Complex.exists_root complexDegreePos
  have nearFirst := rootNearShift 0 (Nat.zero_le _) z root
  have nearLast := rootNearShift (2 * B + 1) le_rfl z root
  let first : ℂ := ((block * L + 0 : ℕ) : ℂ)
  let last : ℂ := ((block * L + (2 * B + 1) : ℕ) : ℂ)
  have difference : last - first = ((2 * B + 1 : ℕ) : ℂ) := by
    dsimp [first, last]
    push_cast
    ring
  have impossibleGap : ((2 * B + 1 : ℕ) : ℝ) ≤ (B : ℝ) + B := by
    calc
      ((2 * B + 1 : ℕ) : ℝ) = dist last first := by
        rw [dist_eq_norm, difference, Complex.norm_natCast]
      _ ≤ dist last z + dist z first := dist_triangle _ _ _
      _ ≤ (B : ℝ) + B := by
        rw [dist_comm last z, dist_eq_norm, dist_eq_norm]
        exact add_le_add nearLast nearFirst
  push_cast at impossibleGap
  linarith

/-- P.M10137:63–110, `w717922`. A lifted Mahler bound excludes a full run of
primitive polynomial values which are zero or powerful away from the specified integer. -/
theorem primitivePowerfulObstructionFromMahler : PowerfulObstructionFromMahler := by
  intro G G' lift mahlerBound r p c primitive degreePos degreeBound discrNonzero
    multiplierNonzero multiplierDividesFactorial allValues
  have prefixFits := blockBudgetFitsLift lift r
  exact rawPrefixObstruction G mahlerBound r p c primitive degreePos degreeBound discrNonzero
    multiplierNonzero multiplierDividesFactorial
    (fun i inside => allValues i (inside.trans_le prefixFits))

end RootFreeMahlerTeaching
