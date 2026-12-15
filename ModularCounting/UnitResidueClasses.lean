module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Choose

public section

/-!
# Count disjoint samples by their modular unit labels

For a coprime pair `(c₀,d₀)`, choose Bézout coefficients `A,B` with
`A*c₀ + B*d₀ = 1`. The linear map `v ↦ A*v.1 + B*v.2` reads the unit
label of any point congruent to `u*(c₀,d₀)` modulo `M`. Samples with
different labels are therefore disjoint, and the number of labels is
Euler's totient `M.totient`.

Source: Levent Alpöge, Anonymous and Claude, project-10, P.M83299,
lines 8–47 (`w261420`). The reversible reading is
`Edition/P/Consequences/U/UnitMultipleResidueClassCounting.lean`,
lines 13–52 (`ArithmeticResults.exists_large_finset_in_unit_multiple_classes`).
The adapted proof uses only Mathlib.
-/

namespace ModularCountingTeaching

/-- Bézout's linear combination recovers the scalar in a labeled residue pair. -/
private theorem bezoutDecodesProduct {M A B c d x y r : ℤ}
    (bezout : A * c + B * d = 1) (first : x ≡ r * c [ZMOD M])
    (second : y ≡ r * d [ZMOD M]) : A * x + B * y ≡ r [ZMOD M] := by
  have combined : A * x + B * y ≡ A * (r * c) + B * (r * d) [ZMOD M] :=
    (first.mul_left A).add (second.mul_left B)
  have target : A * (r * c) + B * (r * d) = r := by
    calc
      A * (r * c) + B * (r * d) = r * (A * c + B * d) := by ring
      _ = r := by rw [bezout, mul_one]
  simpa only [target] using combined

-- Project 10 · P.M83299 · lines 8–47 · w261420 · adapted
/-- Combine samples in the unit multiples of a fixed primitive residue pair. -/
theorem combineUnitResidueClasses {M n : ℕ} (modulusPositive : 1 ≤ M)
    {c₀ d₀ : ℤ} (primitivePair : IsCoprime c₀ d₀) (P : ℤ × ℤ → Prop)
    (enoughInEveryClass : ∀ c d : ℤ, ∃ s : Finset (ℤ × ℤ), n ≤ s.card ∧
      ∀ v ∈ s, P v ∧ v.1 ≡ c [ZMOD M] ∧ v.2 ≡ d [ZMOD M]) :
    ∃ T : Finset (ℤ × ℤ), M.totient * n ≤ T.card ∧ ∀ v ∈ T, P v ∧
      ∃ u : ℤ, IsCoprime u M ∧ v.1 ≡ u * c₀ [ZMOD M] ∧ v.2 ≡ u * d₀ [ZMOD M] := by
  have : NeZero M := ⟨by omega⟩
  let representative (u : (ZMod M)ˣ) : ℤ := ((u : ZMod M).val : ℤ)
  have representativeCast (u : (ZMod M)ˣ) : (representative u : ZMod M) = u := by
    change (((u : ZMod M).val : ℤ) : ZMod M) = u
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  choose samples sampleSpec using fun u : (ZMod M)ˣ =>
    enoughInEveryClass (representative u * c₀) (representative u * d₀)

  -- The same decoder identifies the label on every member of every sample.
  obtain ⟨A, B, bezout⟩ := primitivePair
  let decode (point : ℤ × ℤ) : ZMod M := ((A * point.1 + B * point.2 : ℤ) : ZMod M)
  have decodeSample (u : (ZMod M)ˣ) (point : ℤ × ℤ) (inSample : point ∈ samples u) :
      decode point = u := by
    obtain ⟨-, first, second⟩ := (sampleSpec u).2 point inSample
    have combined := bezoutDecodesProduct bezout first second
    exact ((ZMod.intCast_eq_intCast_iff _ _ M).2 combined).trans (representativeCast u)
  have disjointSamples {u u' : (ZMod M)ˣ} (different : u ≠ u') :
      Disjoint (samples u) (samples u') := by
    apply Finset.disjoint_left.mpr
    intro point inFirst inSecond
    exact different (Units.ext ((decodeSample u point inFirst).symm.trans
      (decodeSample u' point inSecond)))

  refine ⟨Finset.univ.biUnion samples, ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · calc M.totient * n = ∑ _u : (ZMod M)ˣ, n := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
        _ ≤ ∑ u, (samples u).card := Finset.sum_le_sum fun u _ => (sampleSpec u).1
    · intro u _ u' _ different
      exact disjointSamples different
  · intro point inUnion
    obtain ⟨u, -, inSample⟩ := Finset.mem_biUnion.mp inUnion
    obtain ⟨pointProperty, first, second⟩ := (sampleSpec u).2 point inSample
    refine ⟨pointProperty, representative u, ?_, first, second⟩
    have unitRepresentative : IsUnit (((u : ZMod M).val : ℕ) : ZMod M) := by
      rw [ZMod.natCast_zmod_val]
      exact u.isUnit
    exact Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime _ _).mp unitRepresentative)

end ModularCountingTeaching
