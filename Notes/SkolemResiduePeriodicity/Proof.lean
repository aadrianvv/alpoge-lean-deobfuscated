import Notes.SkolemResiduePeriodicity.Bridge
import P.Roth.S.SkolemProblemSpecifications

/-!
The two hypotheses are the expansion over a splitting field and the
late-zero collapse for exponential-polynomial values. Here we transport
that collapse to the integer recurrence; neither hypothesis is reproved.
-/

namespace SkolemResiduePeriodicity
open NumberField Polynomial
open ArithmeticCore.Roth2.Subspace2

-- Project 03 · P.M50225 · lines 20–71 · adapted.
theorem recurrenceZerosPeriodicOfRootCriterion : LastNonzeroZerosPeriodicReduction := by
  classical
  intro A C expansion collapse N M coefficients initial lastNonzero coefficientsBound initialBound
  let integerPolynomial := reverseStateCharacteristicPolynomial (N + 1) coefficients
  let f : ℚ[X] := integerPolynomial.map (Int.castRingHom ℚ)
  let K : Type := Polynomial.SplittingField f
  have : CharZero K := algebraRat.charZero K
  have : NumberField K := { to_finiteDimensional := inferInstanceAs (FiniteDimensional ℚ f.SplittingField) }

  have polynomialData : integerPolynomial.Monic ∧ integerPolynomial.natDegree = N + 1 :=
    characteristicPolynomialMonicAndDegree (N + 1) coefficients
  have rationalDegree : f.natDegree = N + 1 :=
    (polynomialData.1.natDegree_map (Int.castRingHom ℚ)).trans polynomialData.2
  have castCompatibility :
      integerPolynomial.map (Int.castRingHom K) = f.map (algebraMap ℚ K) := by
    dsimp [f]
    rw [Polynomial.map_map]
    congr 1
  have multiplicityCount : (integerPolynomial.map (Int.castRingHom K)).roots.card = N + 1 := by
    rw [castCompatibility, ← (SplittingField.splits f).natDegree_eq_card_roots,
      natDegree_map, rationalDegree]

  obtain ⟨n, α, scale, forms, rootCount, rootInj, rootNonzero, rootBound, coversRoot,
    scaleNonzero, _, degreeBound, coefficientBound, representation⟩ :=
    expansion K N M coefficients initial lastNonzero coefficientsBound initialBound multiplicityCount
  have extensionDegree : Module.finrank ℚ K ≤ (N + 1).factorial := by
    simpa only [rationalDegree] using splittingFieldDegreeAtMostFactorial f
  have includesRoots : f.rootSet K ⊆ Set.range α := by
    intro x hx
    apply coversRoot x
    have vanishes := (mem_rootSet.1 hx).2
    rw [← eval_map_algebraMap, ← castCompatibility] at vanishes
    simpa only [← eval_map_algebraMap, algebraMap_int_eq, integerPolynomial] using vanishes
  have generates : IntermediateField.adjoin ℚ (Set.range α) = ⊤ :=
    generatesOfContainsSplittingRoots f (Set.range α) includesRoots

  exact integerZerosRepeatFromResidueCollapse
    (reverseStateRecurrenceTerm (N + 1) coefficients initial) (exponentialPolynomialValue α forms)
    scale scaleNonzero (skolemResiduePeriod (N + 1)) (levelBound A C (N + 1) M)
    (Nat.factorial_pos _) representation
    (collapse K (N + 1) M n α forms extensionDegree rootCount rootInj rootNonzero rootBound
      generates degreeBound coefficientBound)

end SkolemResiduePeriodicity
