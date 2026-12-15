import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# The local ingredients for clearing denominators

At a finite place v, put q = N(𝔭ᵥ), the absolute norm of its associated
prime ideal. The normalized absolute value of a nonzero element is an
integer power of q. The integer q itself belongs to that prime ideal, so
its absolute value is strictly less than 1. Discreteness then puts it at
most q⁻¹, which is the amount of contraction needed when q is a factor
of a common denominator.

To pass from local estimates to integrality, convert the inequalities
v(x) ≤ 1 back to inequalities for the underlying discrete valuations.
The intersection-of-valuation-rings criterion then puts x in the image
of the ring of integers.

Source: [project-03 P.M36681, lines 74–122](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M36681.lean#L74-L122).
This passage supplies local ingredients, not the global denominator
product, its height bound, or the final discriminant estimate.
-/

noncomputable section

namespace CubicDiscriminantTeaching

open NumberField

variable {F : Type} [Field F] [NumberField F]

-- Project 03 · P.M36681 · line 74
/-- Absolute ideal norm of the prime associated with a finite place. -/
def finitePlaceIdealNorm (place : FinitePlace F) : ℕ :=
  Ideal.absNorm place.maximalIdeal.asIdeal

-- Project 03 · P.M36681 · lines 76–77
theorem finitePlaceIdealNormGtOne (place : FinitePlace F) : 1 < finitePlaceIdealNorm place :=
  NumberField.HeightOneSpectrum.one_lt_absNorm (v := place.maximalIdeal)

-- Project 03 · P.M36681 · lines 79–80
theorem finitePlaceIdealNormRealGtOne (place : FinitePlace F) : 1 < (finitePlaceIdealNorm place : ℝ) := by
  exact_mod_cast finitePlaceIdealNormGtOne place

-- Project 03 · P.M36681 · lines 82–90
/-- The nonzero values of the normalized absolute value lie in the powers of the ideal norm. -/
theorem finitePlaceValueIsNormPower (place : FinitePlace F) {value : F} (nonzero : value ≠ 0) :
    ∃ exponent : ℤ, place value = (finitePlaceIdealNorm place : ℝ) ^ exponent := by
  let valuationValue := place.maximalIdeal.valuation F value
  have valuationNonzero : valuationValue ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr nonzero
  -- The normalization sends a nonzero discrete value to a power of the ideal norm.
  refine ⟨Multiplicative.toAdd (WithZero.unzero valuationNonzero), ?_⟩
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ valuationNonzero, NNReal.coe_zpow, NNReal.coe_natCast]
  rfl

-- Project 03 · P.M36681 · lines 92–94
theorem finitePlaceNatCastLeOne (place : FinitePlace F) (integer : ℕ) : place (integer : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := place.maximalIdeal) integer

-- Project 03 · P.M36681 · lines 96–112
/-- Multiplication by the ideal norm contracts this absolute value by at least its inverse. -/
theorem finitePlaceIdealNormAtMostInverse (place : FinitePlace F) :
    place (finitePlaceIdealNorm place : F) ≤ (finitePlaceIdealNorm place : ℝ)⁻¹ := by
  have normInPrime : ((finitePlaceIdealNorm place : ℕ) : 𝓞 F) ∈ place.maximalIdeal.asIdeal :=
    Ideal.absNorm_mem _
  have normBelowOne : place (finitePlaceIdealNorm place : F) < 1 := by
    have insideMaximalBall := (FinitePlace.norm_lt_one_iff_mem (K := F) (v := place.maximalIdeal) _).mpr normInPrime
    rw [FinitePlace.norm_embedding_eq, map_natCast] at insideMaximalBall
    exact insideMaximalBall
  have normNonzero : (finitePlaceIdealNorm place : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_lt_one.trans (finitePlaceIdealNormGtOne place)))
  have normGtOne := finitePlaceIdealNormRealGtOne place
  obtain ⟨exponent, normIsPower⟩ := finitePlaceValueIsNormPower place normNonzero
  have exponentNegative : exponent < 0 := by
    apply (zpow_lt_zpow_iff_right₀ normGtOne).mp
    rw [zpow_zero, ← normIsPower]
    exact normBelowOne
  calc
    place (finitePlaceIdealNorm place : F) = (finitePlaceIdealNorm place : ℝ) ^ exponent := normIsPower
    _ ≤ (finitePlaceIdealNorm place : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ normGtOne.le (by omega)
    _ = _ := zpow_neg_one _

-- Project 03 · P.M36681 · lines 114–122
/-- A number-field element lying in every finite-place unit ball is integral. -/
theorem integralOfFinitePlacesLeOne {value : F} (boundedAtEveryPlace : ∀ place : FinitePlace F, place value ≤ 1) :
    IsIntegral ℤ value := by
  -- Transfer from normalized absolute values to the valuations of height-one primes.
  have valuationBounds (prime : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
      prime.valuation F value ≤ 1 := by
    have normalizedBound := boundedAtEveryPlace (FinitePlace.mk prime)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at normalizedBound
    have normGtOne := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (v := prime)
    exact (WithZeroMulInt.toNNReal_le_one_iff normGtOne).mp (by exact_mod_cast normalizedBound)
  -- An element integral at every height-one prime comes from the ring of integers.
  obtain ⟨integer, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) (K := F) value valuationBounds
  exact RingOfIntegers.isIntegral_coe integer

end CubicDiscriminantTeaching
