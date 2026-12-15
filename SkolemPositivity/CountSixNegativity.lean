import P.Roth.M.MultiplicitySixEffectiveNegativity
import SkolemPositivity.BoundedPhaseSearch

/-!
# A bounded search for a negative term at dominant count six

Fix a residue class whose dominant multiplicity is six. Assume it is not stable
and does not have the excluded critical form. Given a requested start index
`N`, we want a negative term at some class index `m ≥ N`, with a computable
upper bound on `m` that depends only on `N`, the order and the height.

* If the leading part oscillates, the supplied waiting-time bound already
  yields a negative recurrence term.
* Otherwise the supplied normal form allows a search for a phase making the
  dominant part negative. Start this search past the sign-agreement cutoff as
  well as `N`, so that the recurrence term has the same negative sign.

The maximum of the two upper bounds is computable without first deciding which
branch applies. This is a reduction: the normal-form bounds and the two
cutoff results are hypotheses. The proof uses `negativeIndexInCriticalPhaseWindow`,
the teaching translation of the phase search in `P.M43685`.

Source · project-03 · P.M38139 (Alpöge, Anonymous and Claude). This adaptation
keeps the original interface and reworks the proofs around the two search
windows. The definitions of the normal-form hypotheses are imported from
the reversible reading `Edition/P/Roth/M/MultiplicitySixEffectiveNegativity.lean`.
-/

namespace SkolemPositivityTeaching

open ArithmeticCore.Roth2.Positivity2 ArithmeticCore.Roth2.Subspace2 Polynomial

-- Project 03 · P.M38139 · lines 26–31 · adapted
private theorem naturalPowerPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  -- Keep the base fixed; primitive recursion multiplies by it at each step.
  have multiplyByBase : Primrec₂ (fun (base : ℕ) (step : ℕ × ℕ) => step.2 * base) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun base step => step.2 * base)
    (Primrec.const 1) multiplyByBase).of_eq fun base exponent => ?_
  induction exponent with
  | zero => rfl
  | succ exponent previous => simp only [previous, pow_succ]

-- Project 03 · P.M38139 · lines 33–46 · adapted
private theorem criticalSearchBoundComputable {Input : Type} [Primcodable Input]
    {start inverseSlope coefficientBound offsetBound inverseGap separation : Input → ℕ}
    (startComputable : Computable start) (slopeComputable : Computable inverseSlope)
    (coefficientComputable : Computable coefficientBound) (offsetComputable : Computable offsetBound)
    (gapComputable : Computable inverseGap) (separationComputable : Computable separation) :
    Computable fun x => criticalSearchBound (start x) (inverseSlope x) (coefficientBound x)
      (offsetBound x) (inverseGap x) (separation x) := by
  have addFunctions {f g : Input → ℕ} (fComputable : Computable f) (gComputable : Computable g) :
      Computable fun x => f x + g x := Primrec.nat_add.to_comp.comp fComputable gComputable
  have multiplyFunctions {f g : Input → ℕ} (fComputable : Computable f) (gComputable : Computable g) :
      Computable fun x => f x * g x := Primrec.nat_mul.to_comp.comp fComputable gComputable
  have powerFunctions {f g : Input → ℕ} (fComputable : Computable f) (gComputable : Computable g) :
      Computable fun x => f x ^ g x := naturalPowerPrimrec.to_comp.comp fComputable gComputable
  have naturalConstant (n : ℕ) : Computable (fun _ : Input => n) := Computable.const n

  have offsetGapBudget : Computable (fun x =>
      inverseGap x * (72 * coefficientBound x + 32 * offsetBound x)) :=
    multiplyFunctions gapComputable
      (addFunctions (multiplyFunctions (naturalConstant 72) coefficientComputable)
        (multiplyFunctions (naturalConstant 32) offsetComputable))
  have earlyIndexBudget : Computable (fun x => 16 * separation x ^ start x) :=
    multiplyFunctions (naturalConstant 16) (powerFunctions separationComputable startComputable)
  have slopeBudget : Computable (fun x => 18 * inverseSlope x * offsetBound x) :=
    multiplyFunctions (multiplyFunctions (naturalConstant 18) slopeComputable) offsetComputable
  have exponentComputable : Computable (fun x =>
      start x + inverseGap x * (72 * coefficientBound x + 32 * offsetBound x) +
        16 * separation x ^ start x + 18 * inverseSlope x * offsetBound x + 24) :=
    addFunctions (addFunctions (addFunctions (addFunctions startComputable offsetGapBudget)
      earlyIndexBudget) slopeBudget) (naturalConstant 24)
  unfold criticalSearchBound
  exact multiplyFunctions (naturalConstant 16) (powerFunctions separationComputable exponentComputable)

-- Project 03 · P.M38139 · lines 48–57 · adapted
theorem nonemptyWithPositiveRadiusOfCountSix {size : ℕ} {bases : Fin size → ℂ}
    {polynomials : Fin size → ℂ[X]} (basesNonzero : ∀ i, bases i ≠ 0)
    (countSix : dominantMultiplicitySum bases polynomials = 6) :
    0 < size ∧ 0 < dominantModulus2 bases := by
  have dominantIndicesNonempty : (maximalModulusIndices bases).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro empty
    simp [dominantMultiplicitySum, empty] at countSix
  obtain ⟨index, dominant⟩ := dominantIndicesNonempty
  have normEqRadius : ‖bases index‖ = dominantModulus2 bases := (Finset.mem_filter.mp dominant).2
  have normPositive : 0 < ‖bases index‖ := norm_pos_iff.mpr (basesNonzero index)
  exact ⟨Fin.pos index, normEqRadius ▸ normPositive⟩

-- Project 03 · P.M38139 · lines 59–102 · adapted
theorem computableNegativeWitnessOfCountSix
    (effectiveSignAgreement : ComputableSignAgreementThreshold)
    (effectiveOscillationWindow : OscillatingWindowEffective)
    (effectiveNormalFormBounds : HasComputableMultSixBounds) :
    CriticalNegativeEffective := by
  obtain ⟨signCutoff, signCutoffComputable, agreesInSign⟩ := effectiveSignAgreement
  obtain ⟨oscillationCutoff, waitingTime, oscillationCutoffComputable, waitingTimeComputable,
    negativeInWindow⟩ := effectiveOscillationWindow
  obtain ⟨inverseSlope, coefficientBound, offsetBound, inverseGap, separation,
    slopeComputable, coefficientComputable, offsetComputable, gapComputable, separationComputable,
    normalForm⟩ := effectiveNormalFormBounds

  let oscillationStart (start order height : ℕ) := max start (oscillationCutoff order height)
  let phaseStart (start order height : ℕ) := max start (signCutoff order height)
  let oscillationUpper (input : ℕ × ℕ × ℕ) :=
    oscillationStart input.1 input.2.1 input.2.2 + waitingTime input.2.1 input.2.2
  let phaseUpper (input : ℕ × ℕ × ℕ) :=
    criticalSearchBound (phaseStart input.1 input.2.1 input.2.2)
      (inverseSlope input.2.1 input.2.2 + 1) (coefficientBound input.2.1 input.2.2)
      (offsetBound input.2.1 input.2.2) (inverseGap input.2.1 input.2.2 + 1)
      (separation input.2.1 input.2.2 + 1)

  refine ⟨fun input => max (oscillationUpper input) (phaseUpper input), ?_, ?_⟩
  · have readStart : Computable fun input : ℕ × ℕ × ℕ => input.1 := Computable.fst
    have readOrder : Computable fun input : ℕ × ℕ × ℕ => input.2.1 :=
      Computable.fst.comp Computable.snd
    have readHeight : Computable fun input : ℕ × ℕ × ℕ => input.2.2 :=
      Computable.snd.comp Computable.snd
    have onOrderAndHeight {f : ℕ → ℕ → ℕ} (fComputable : Computable₂ f) :
        Computable fun input : ℕ × ℕ × ℕ => f input.2.1 input.2.2 :=
      fComputable.comp readOrder readHeight
    have addOne {f : ℕ × ℕ × ℕ → ℕ} (fComputable : Computable f) :
        Computable fun input => f input + 1 :=
      Primrec.nat_add.to_comp.comp fComputable (Computable.const 1)
    have maxComputable {f g : ℕ × ℕ × ℕ → ℕ} (fComputable : Computable f)
        (gComputable : Computable g) : Computable fun input => max (f input) (g input) :=
      Primrec.nat_max.to_comp.comp fComputable gComputable
    have oscillationUpperComputable : Computable oscillationUpper :=
      Primrec.nat_add.to_comp.comp
        (maxComputable readStart (onOrderAndHeight oscillationCutoffComputable))
        (onOrderAndHeight waitingTimeComputable)
    have phaseUpperComputable : Computable phaseUpper :=
      criticalSearchBoundComputable
        (maxComputable readStart (onOrderAndHeight signCutoffComputable))
        (addOne (onOrderAndHeight slopeComputable)) (onOrderAndHeight coefficientComputable)
        (onOrderAndHeight offsetComputable) (addOne (onOrderAndHeight gapComputable))
        (addOne (onOrderAndHeight separationComputable))
    exact maxComputable oscillationUpperComputable phaseUpperComputable
  · intro start order height coefficients sequence recurrence residue residueInRange
      size bases polynomials classForm countSix notCritical notStable
    by_cases oscillates : IsOscillatingClass2 bases polynomials
    · -- The oscillation window bounds a negative term of the sequence itself.
      obtain ⟨m, afterStart, beforeEnd, negativeTerm⟩ :=
        negativeInWindow order height coefficients sequence recurrence residue residueInRange
          size bases polynomials classForm oscillates (oscillationStart start order height)
          (le_max_right _ _)
      have withinOscillationUpper : m ≤ oscillationUpper (start, order, height) := beforeEnd.le
      exact ⟨m, (le_max_left _ _).trans afterStart,
        withinOscillationUpper.trans (le_max_left _ _), negativeTerm⟩
    · obtain ⟨nonempty, radiusPositive⟩ :=
        nonemptyWithPositiveRadiusOfCountSix classForm.2.1 countSix
      obtain ⟨rotation, target, A, B, C, defect, rotationUnit, targetUnit, slopeLower, slopeUpper,
        sineUpper, offsetUpper, torsionGap, targetGap, defectCases, dominantFormula⟩ :=
        normalForm order height coefficients sequence recurrence residue residueInRange
          size bases polynomials classForm countSix notCritical notStable oscillates

      -- Pass positive natural parameters to the finite phase search.
      have castSuccessor (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have slopeForSearch : 1 / ((inverseSlope order height + 1 : ℕ) : ℝ) ≤ A := by
        rwa [castSuccessor]
      have torsionGapForSearch (q : ℕ) (positive : 0 < q) :
          1 / ((separation order height + 1 : ℕ) : ℝ) ^ q ≤ ‖rotation ^ q - 1‖ := by
        rw [castSuccessor]
        exact torsionGap q positive
      have targetGapForSearch (m : ℕ) (missesTarget : rotation ^ m ≠ target) :
          1 / ((separation order height + 1 : ℕ) : ℝ) ^ (m + 1) ≤ ‖rotation ^ m - target‖ := by
        rw [castSuccessor]
        exact targetGap m missesTarget
      have defectForSearch :
          (0 < inverseGap order height + 1 ∧ 1 / ((inverseGap order height + 1 : ℕ) : ℝ) ≤ -defect) ∨
            (defect = 0 ∧ 7 * A ≤ |B|) := by
        rcases defectCases with strictlyNegative | zeroWithLargeSine
        · exact Or.inl ⟨Nat.succ_pos _, by rwa [castSuccessor]⟩
        · exact Or.inr zeroWithLargeSine
      obtain ⟨m, afterStart, beforeEnd, negativePhase⟩ :=
        negativeIndexInCriticalPhaseWindow
          (inverseSlope := inverseSlope order height + 1) (inverseGap := inverseGap order height + 1)
          (separation := separation order height + 1) rotationUnit targetUnit (Nat.succ_pos _)
          slopeForSearch slopeUpper sineUpper offsetUpper (Nat.succ_le_succ (Nat.zero_le _))
          torsionGapForSearch targetGapForSearch defectForSearch (phaseStart start order height)
      have withinPhaseUpper : m ≤ phaseUpper (start, order, height) := beforeEnd
      refine ⟨m, (le_max_left _ _).trans afterStart, withinPhaseUpper.trans (le_max_right _ _), ?_⟩

      -- Multiplication by the positive radius power preserves negativity.
      have dominantNegative : realDominantPart bases polynomials m m < 0 := by
        rw [dominantFormula]
        exact mul_neg_of_pos_of_neg (pow_pos radiusPositive m) negativePhase
      have pastSignCutoff : signCutoff order height ≤ m := (le_max_right _ _).trans afterStart
      have productPositive := agreesInSign order height coefficients sequence recurrence residue
        residueInRange size bases polynomials classForm nonempty m pastSignCutoff
      have termNegative : (sequence (skolemResiduePeriod order * m + residue) : ℝ) < 0 :=
        neg_of_mul_pos_left productPositive dominantNegative.le
      exact_mod_cast termNegative

end SkolemPositivityTeaching
