import RationalAbc.LocalEstimate.DualCharacterImage

/-!
# One family of maps for the weight cutoffs

Project 11, P.M92145. Reading of Alpöge–Anonymous–Claude.
Specialize the image formula to the low and high weight regions.
Their images are respectively the entire dual and zero at the truncation
threshold. This gives surjectivity and the exact kernel. The construction
chooses zero for N > p, where the map conditions impose no requirement.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

open DualConstruction in
theorem exists_dualityData {c : ℕ → ℕ} (hc : CharacterCoefficients p c) (K : Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, WittDualityData p dep K π (integerCharacterPolynomial p dep c K) := by
  classical
  choose π₀ hImage hTranslate using fun (N : ℝ) (hN : N ≤ p) => exists_dualityMap (dep := dep) (K := K) hc hN
  have hHigh : ∀ N hN τ γ, (dualWeightGE p dep K τ γ).map (π₀ N hN) = truncatedAnnihilator p dep K N (weightBelow p dep K τ γ) := fun N hN τ γ => by
    simpa only [dualWeightGE, weightBelow, dualWeight_eq_degreeWeight, indexWeight_eq_degreeWeight, not_le] using hImage N hN fun w => γ ≤ degreeWeight p dep τ w
  have hle : ∀ N hN τ γ, (dualWeightLE p dep K τ γ).map (π₀ N hN) = truncatedAnnihilator p dep K N (weightAbove p dep K τ γ) := fun N hN τ γ => by
    simpa only [dualWeightLE, weightAbove, dualWeight_eq_degreeWeight, indexWeight_eq_degreeWeight, not_le] using hImage N hN fun w => degreeWeight p dep τ w ≤ γ
  have hlt : ∀ N hN, (dualWeightLT p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annihilator_weightAtLeast]
    simpa only [dualWeightLT, weightAtLeast, dualWeight_eq_degreeWeight, indexWeight_eq_degreeWeight, not_lt] using hImage N hN fun w => degreeWeight p dep 1 w < N
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constantCoeff_integerCharacterPolynomial hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact ker_of_dual_images _ (hlt N hN) ((hHigh N hN 1 N).trans annihilator_weightBelow)
  · exact hTranslate N hN z _ _ (hle N hN _ θ)
  · exact hHigh N hN τ γ

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
