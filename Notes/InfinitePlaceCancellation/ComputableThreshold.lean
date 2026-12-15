import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import P.Roth.E.ExplicitHeightGapForNontorsionElements
import P.Roth.P.PolynomialExponentialSumBounds
import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

/-!
# Compute the exact infinite-place cutoffs

A bounded maximum is computed by starting at zero and appending one
candidate at a time. This one recursion serves three uses: the strict
prefix in the recurrence zero constant and the two inclusive prefixes
in the infinite-place threshold. The same original formulas are used
for the height gap, the reindexed proximity, and both cutoff budgets.

This file certifies arithmetic of natural numbers only. It does not
prove the subspace estimate, the height gap, or the real inequalities
that make the numerical cutoff valid.
-/

namespace InfinitePlaceCutoffComputability
open ArithmeticCore.Roth2.Subspace2

private theorem cadd {σ : Type} [Primcodable σ] {f g : σ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem cmul {σ : Type} [Primcodable σ] {f g : σ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem cpow {σ : Type} [Primcodable σ] {f g : σ → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem cchoose2 {σ : Type} [Primcodable σ] {f : σ → ℕ}
    (hf : Computable f) : Computable fun a => (f a).choose 2 :=
  (Primrec.nat_div.to_comp.comp
    (cmul hf (Primrec.nat_sub.to_comp.comp hf (Computable.const 1))) (Computable.const 2)).of_eq
    fun a => (Nat.choose_two_right (f a)).symm

private theorem prefixMaximumAsRecursion (values : ℕ → ℕ) (length : ℕ) :
    (Finset.range length).sup values = Nat.rec (motive := fun _ => ℕ) 0 (fun j best => max (values j) best) length := by
  induction length with
  | zero => simp
  | succ length ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

private theorem computablePrefixMaximum {σ : Type} [Primcodable σ]
    {length : σ → ℕ} {value : σ × ℕ → ℕ} (size : Computable length) (values : Computable value) :
    Computable fun a => (Finset.range (length a)).sup fun j => value (a, j) := by
  have step : Computable fun x : σ × ℕ × ℕ => max (value (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (values.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) size (Computable.const 0) step.to₂).of_eq fun a =>
    (prefixMaximumAsRecursion (fun j => value (a,j)) (length a)).symm

-- Project 03 · P.M48687 · lines 145–154 · w409282 · adapted
theorem heightGapDenominatorComputable : Computable heightGapDenominator := by
  have power : Computable (fun d : ℕ => 6^d) := cpow (Computable.const 6) Computable.id
  have base : Computable (fun d : ℕ => 2 * 6^d + 1) :=
    cadd (cmul (Computable.const 2) power) (Computable.const 1)
  have size : Computable (fun d : ℕ => (2 * 6^d + 1) ^ (d+1)) :=
    cpow base (cadd Computable.id (Computable.const 1))
  have count : Computable powerCountThreshold :=
    cadd (cmul Computable.id size) (Computable.const 1)
  exact cmul (cmul (Computable.const 2) Computable.id) count

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ

-- Project 03 · P.M46085 · lines 39–46 · w552131 · adapted
theorem adjustedProximityConstantComputable {A : Triple → ℕ} (hA : Computable A) :
    Computable fun p : Triple => kappa40_2 (fun n d t => A (n,d,t)) p.1 p.2.1 p.2.2 := by
  have length : Computable fun p : Triple => p.1 := Computable.fst
  have degree : Computable fun p : Triple => p.2.1 := Computable.fst.comp Computable.snd
  have precision : Computable fun p : Triple => p.2.2 := Computable.snd.comp Computable.snd
  have padding : Computable fun p : Triple => (p.2.2 + 1) * (p.1.choose 2 + 1) :=
    cmul (cadd precision (Computable.const 1)) (cadd (cchoose2 length) (Computable.const 1))
  exact cadd (hA.comp (length.pair (degree.pair padding)))
    (cmul (cmul (Computable.const 2) length) length)

-- Project 03 · P.M29144 · lines 10–41 · w908582 / w572761 / w064232 · adapted
set_option smartUnfolding false in
theorem recurrenceConstantComputable {A : Triple → ℕ} {G : ℕ → ℕ}
    (hA : Computable A) (hG : Computable G) :
    Computable fun p : Triple => exponentialZeroBoundConstant (fun n d t => A (n,d,t)) G p.1 p.2.1 p.2.2 := by
  have length : Computable fun p : Triple => p.1 := Computable.fst
  have polynomialDegree : Computable fun p : Triple => p.2.1 := Computable.fst.comp Computable.snd
  have fieldDegree : Computable fun p : Triple => p.2.2 := Computable.snd.comp Computable.snd
  have gap : Computable fun p : Triple => G p.2.2 := hG.comp fieldDegree
  have values : Computable fun x : Triple × ℕ => A (x.2, x.1.2.2, 0) :=
    hA.comp (Computable.snd.pair ((fieldDegree.comp Computable.fst).pair (Computable.const 0)))
  have maxOverShortSubsums :
      Computable fun p : Triple => maxConstantUpTo (fun n d t => A (n,d,t)) p.1 p.2.2 :=
    (computablePrefixMaximum length values).of_eq fun _ => rfl
  have shape : Computable fun p : Triple => 2 * (p.1 ^ 2 + 2) :=
    cmul (Computable.const 2) (cadd (cpow length (Computable.const 2)) (Computable.const 2))
  have polynomialBudget : Computable fun p : Triple => p.1 + 1 + p.1 * p.2.1 :=
    cadd (cadd length (Computable.const 1)) (cmul length polynomialDegree)
  have bothParts : Computable fun p : Triple =>
      2 * G p.2.2 * (2 * (p.1 ^ 2 + 2) * (p.1 + 1 + p.1 * p.2.1) +
        maxConstantUpTo (fun n d t => A (n,d,t)) p.1 p.2.2) +
      (G p.2.2 * (2 * (p.1 ^ 2 + 2) * p.1 * p.2.1)) ^ 2 :=
    cadd (cmul (cmul (Computable.const 2) gap) (cadd (cmul shape polynomialBudget) maxOverShortSubsums))
      (cpow (cmul gap (cmul (cmul shape length) polynomialDegree)) (Computable.const 2))
  exact bothParts.of_eq fun p => by rw [exponentialZeroBoundConstant]

-- Project 03 · P.M11841 · lines 245–282 · w291458 / w075095 · adapted
set_option smartUnfolding false in
theorem sumThresholdComputable {A R : Triple → ℕ} {G : ℕ → ℕ}
    (hA : Computable A) (hR : Computable R) (hG : Computable G) :
    Computable fun p : Quad => exponentialSumThreshold
      (fun n d t => A (n,d,t)) (fun n e d => R (n,e,d)) G p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have length : Computable fun p : Quad => p.1 := Computable.fst
  have polynomialDegree : Computable fun p : Quad => p.2.1 := Computable.fst.comp Computable.snd
  have fieldDegree : Computable fun p : Quad => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have precision : Computable fun p : Quad => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have inclusiveSize : Computable fun p : Quad => p.1 + 1 := cadd length (Computable.const 1)
  have precisionPlusOne : Computable fun p : Quad => p.2.2.2 + 1 := cadd precision (Computable.const 1)
  have adjustedPrecision : Computable fun p : Quad => 4 * p.2.2.1 * (p.2.2.2 + 1) :=
    cmul (cmul (Computable.const 4) fieldDegree) precisionPlusOne
  have proximityValues : Computable fun x : Quad × ℕ => A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((fieldDegree.comp Computable.fst).pair (adjustedPrecision.comp Computable.fst)))
  have proximityMax : Computable fun p : Quad =>
      maxAdjustedSubspaceBound (fun n d t => A (n,d,t)) p.1 p.2.2.1 p.2.2.2 :=
    (computablePrefixMaximum inclusiveSize proximityValues).of_eq fun _ => rfl
  have zeroValues : Computable fun x : Quad × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((polynomialDegree.comp Computable.fst).pair (fieldDegree.comp Computable.fst)))
  have zerosMax : Computable fun p : Quad =>
      maxSubsumBound (fun n e d => R (n,e,d)) p.1 p.2.1 p.2.2.1 :=
    (computablePrefixMaximum inclusiveSize zeroValues).of_eq fun _ => rfl
  have gap : Computable fun p : Quad => G p.2.2.1 := hG.comp fieldDegree
  have polyScale : Computable fun p : Quad => 6 * G p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    cmul (cmul (cmul (cmul (Computable.const 6) gap) precisionPlusOne) fieldDegree)
      (cpow length (Computable.const 3))
  have polyDegreePlusOne : Computable fun p : Quad => 1 + p.2.1 := cadd (Computable.const 1) polynomialDegree
  have termBudget : Computable fun p : Quad =>
      2 * (6 * G p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 * (1 + p.2.1)) +
        (6 * G p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 * p.2.1) ^ 2 + 1 :=
    cadd (cadd (cmul (Computable.const 2) (cmul polyScale polyDegreePlusOne))
      (cpow (cmul polyScale polynomialDegree) (Computable.const 2))) (Computable.const 1)
  have proximityBudget : Computable fun p : Quad =>
      2 * (G p.2.2.1 * maxAdjustedSubspaceBound (fun n d t => A (n,d,t)) p.1 p.2.2.1 p.2.2.2 +
        2 * G p.2.2.1 * (1 + p.2.1)) + (2 * G p.2.2.1 * p.2.1)^2 + 1 :=
    cadd (cadd (cmul (Computable.const 2)
      (cadd (cmul gap proximityMax) (cmul (cmul (Computable.const 2) gap) polyDegreePlusOne)))
      (cpow (cmul (cmul (Computable.const 2) gap) polynomialDegree) (Computable.const 2))) (Computable.const 1)
  apply (cadd (cadd (cadd termBudget proximityBudget) zerosMax) (Computable.const 1)).of_eq
  intro p
  rfl

end InfinitePlaceCutoffComputability
