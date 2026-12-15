import P.Roth.R.RecurrenceZeroBoundAssembly
import P.Roth.R.RecurrenceZeroIndexAssembly
import P.Roth.E.ExponentialPolynomialInterpolationBounds
import P.Roth.E.ExponentialPolynomialProgressionBounds
import P.Roth.S.ShiftOperatorRecurrenceSolutions
import P.Roth.E.ExponentialPolynomialInitialVanishing
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers
import P.Roth.I.IntegerRootCoefficientBound
import P.Roth.R.RecurrenceZeroFromRootFacts
import P.Roth.R.RecurrenceSequenceIterationFacts
import P.Roth.R.RecurrenceRootIntegralityBound
import P.Roth.E.EarlyZeroOfPeriodicSequence
import P.Roth.S.SkolemPeriodAndBoundComputability
import P.Roth.R.RecurrenceBoundFromRootCriterion
import P.Roth.R.RecurrenceZeroBoundInduction
import SkolemZero.TrailingZeroShift
import SkolemZero.ComputePaddedRecurrenceTerms
import SkolemZero.DecideZerosByBoundedSearch

/-!
# Decide whether a Skolem sequence has any zero

The arithmetic inputs give two logically separate facts about the same
search cutoff. The cutoff is computable. And if any zero exists, then a
zero exists at or below it, because a tail zero can be moved into the
first period after the periodicity cutoff. Only after producing both
facts do we pass the cutoff to the inclusive finite search.

This is conditional on the archived arithmetic inputs. It does not bound
running time or compute the full zero-set description.
-/

namespace SkolemZeroTeaching
open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M85133 · lines 27–31 · adapted
/-- The arithmetic bounds and the trailing-zero shift give periodic zeros
without requiring a nonzero last coefficient. -/
private theorem periodicityForFirstZero
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : SkolemPeriodicBoundFromAux A C :=
  recurrence_bound_of_hypotheses
    exp_poly_initial_vanishing polyExpSeq_satisfies_recurrence
    rec_seq_initial_recurrence_unique recurrence_root_integral_bounded
    interpolation_bound_of_uniqueness recurrence_zero_bound_of_root_facts
    integer_root_abs_le_of_coeff_bound form_height_le_log_of_house_bound
    exp_poly_progression_bound recurrence_zero_bound_of_inputs
    recurrence_bound_of_root_criterion shiftAfterDroppingZeroLastCoefficient
    recurrence_zero_bound_by_induction A C

-- Project 03 · P.M85133 · lines 40–45, 47–53 · adapted
/-- Construct the endpoint, certify its computability, and justify the bound
on a first zero. No recurrence terms are evaluated at this stage. -/
private theorem computableSearchBoundFromArithmeticInputs : SkolemBoundExistsFromAux := by
  rintro ⟨inputA, inputAComputable, inputABound⟩ ⟨inputC, inputCComputable, inputCBound⟩
  let A : ℕ → ℕ → ℕ → ℕ := fun order exponent degree => inputA (order, exponent, degree)
  let C : ℕ → ℕ → ℕ := fun order degree => inputC (order, degree)
  have AComputable : Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) :=
    inputAComputable.of_eq fun _ => rfl
  have CComputable : Computable (fun q : ℕ × ℕ => C q.1 q.2) :=
    inputCComputable.of_eq fun _ => rfl
  have cutoffComputable : Computable₂ (zeroSearchCutoff A C) :=
    (computable_skolem_period_and_bounds A C AComputable CComputable).2.2
  have periodic : UniformZeroPeriodicity skolemResiduePeriod (zeroPeriodicityCutoff A C) :=
    periodicityForFirstZero A C inputABound inputCBound
  have cutoffSuffices : FirstZeroWithinBound (zeroSearchCutoff A C) := by
    -- The search cutoff is the periodicity cutoff plus one full period.
    change FirstZeroWithinBound
      (fun order height => zeroPeriodicityCutoff A C order height + skolemResiduePeriod order)
    exact early_zero_of_modular_periodicity skolemResiduePeriod (zeroPeriodicityCutoff A C) periodic
  exact ⟨zeroSearchCutoff A C, cutoffComputable, cutoffSuffices⟩

-- Project 03 · P.M85133 · lines 47–53 · adapted
/-- Use the constructed cutoff in the closed interval search `[0, cutoff]`. -/
theorem decideSkolemZerosFromArithmeticBounds : SkolemDecidableFromAux := by
  intro exponentialBounds discriminantBounds
  obtain ⟨cutoff, cutoffComputable, cutoffSuffices⟩ :=
    computableSearchBoundFromArithmeticInputs exponentialBounds discriminantBounds
  exact decideSkolemZerosByBoundedSearch computePaddedRecurrenceTerms
    cutoff cutoffComputable cutoffSuffices

end SkolemZeroTeaching
