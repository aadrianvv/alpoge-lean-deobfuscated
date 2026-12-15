import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import P.Roth.A.ArithmeticAuxiliaryDataRequirements
import Mathlib.Data.Nat.Factorial.Basic
import Notes.RecurrenceCoefficientTowerTail.Frontier

/-!
Project 03 · P.M15024:225–246.
The common witness cutoff multiplies one polynomial prefactor by
one plus the costs of its archimedean, finite-place and minor terms.
All three costs can be put at height one. The four earlier small
cost estimates are named explicitly; no witnesses are constructed here.
-/

namespace AuxiliaryCostTowerTeaching

open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open FixedK30TowerTeaching

attribute [local irreducible] ImportedBelow

/-- The four earlier numerical inputs actually used by the auxiliary budget. -/
structure AuxiliarySlotEnvelopes : Prop where
  rank : ∀ {y N t : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 t →
    ImportedBelow 0 y 15 (rankBound2 N t)
  approximationDenominator : ∀ {y N q d t : ℕ}, 20 ≤ y →
    ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q → ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t →
    ImportedBelow 1 y 70 (approxDenominator N q d t)
  maximumWeight : ∀ {y N q t : ℕ}, 20 ≤ y →
    ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q → ImportedBelow 0 y 0 t →
    ImportedBelow 0 y 50 (maxExponent2 N q t)
  controlSlots : ∀ {y N q t : ℕ}, 20 ≤ y →
    ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q → ImportedBelow 0 y 0 t →
    ImportedBelow 1 y 25 (controlCount N q t)

/-- The discriminant multiplier is only a height-zero polynomial in the degree. -/
private theorem discriminantScaleBelow {y d : ℕ} (room : 20 ≤ y)
    (degree : ImportedBelow 0 y 0 d) : ImportedBelow 0 y 6 (discriminantHeightConstant d) := by
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have sixteen := tower_bound_of_le_two_pow_twenty (h := 0) room 16
  exact sixteen.mul ((degree.add one).pow 2)

/-- The minor overhead in the archimedean cost is still at height zero. -/
private theorem archimedeanOverheadBelow {y N d : ℕ} (room : 20 ≤ y)
    (order : ImportedBelow 0 y 0 N) (degree : ImportedBelow 0 y 0 d) :
    ImportedBelow 0 y 20 (kappa24_2 N d) := by
  have one := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have three := tower_bound_of_le_two_pow_twenty (h := 0) room 3
  have fieldPenalty := discriminantScaleBelow room degree
  have quadraticOrder := (degree.add one).mul (order.pow 2)
  have linearOrder := (degree.add one).mul order
  have doubledOrder := two.mul order
  have throughLinear := (fieldPenalty.add quadraticOrder).add linearOrder
  exact (((throughLinear.add doubledOrder).add degree).add three).mono (by decide : 16 ≤ 20)

/-- The denominator's allowance of 70 controls the archimedean term. -/
private theorem archimedeanCostBelow {y N q d t u : ℕ} (room : 20 ≤ y)
    (order : ImportedBelow 0 y 0 N) (degree : ImportedBelow 0 y 0 d)
    (denominator : ImportedBelow 1 y 70 (approxDenominator N q d t)) :
    ImportedBelow 1 y 80 (kappa25_2 N q d t u) := by
  have oneSmall := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have eightSmall := tower_bound_of_le_two_pow_twenty (h := 0) room 8
  have one := tower_bound_of_le_two_pow_twenty (h := 1) room 1
  have orderFactor := (eightSmall.mul (order.add oneSmall)).up
  have overhead := (archimedeanOverheadBelow room order degree).up
  exact ((orderFactor.mul (denominator.add one)).mul overhead).mono (by decide : 76 ≤ 80)

/-- Separate the finite-place base count, weight costs and rank costs
before multiplying by the discriminant scale. -/
private theorem finitePlaceCostBelow {y N q d t u : ℕ} (room : 20 ≤ y)
    (order : ImportedBelow 0 y 0 N) (degree : ImportedBelow 0 y 0 d)
    (rank : ImportedBelow 1 y 15 (rankBound2 N t))
    (weight : ImportedBelow 1 y 50 (maxExponent2 N q t))
    (slots : ImportedBelow 1 y 25 (controlCount N q t)) :
    ImportedBelow 1 y 80 (kappa26_2 N q d t u) := by
  have twoSmall := tower_bound_of_le_two_pow_twenty (h := 0) room 2
  have two := tower_bound_of_le_two_pow_twenty (h := 1) room 2
  have one := tower_bound_of_le_two_pow_twenty (h := 1) room 1
  have baseSlots := slots.mul degree.up
  have offsetWeight := ((degree.add twoSmall).up.mul weight).mul slots
  have degreeWeight := (weight.mul slots).mul degree.up
  have degreeRankSlots := (rank.mul slots).mul degree.up
  have degreeRank := rank.mul degree.up
  -- Keep the original addition order so no reindexing lemma is needed.
  have throughWeights := ((two.add baseSlots).add offsetWeight).add degreeWeight
  have throughRanks := ((throughWeights.add slots).add degreeRankSlots).add degreeRank
  have scaled := (discriminantScaleBelow room degree).up.mul throughRanks
  exact ((scaled.add order.up).add one).mono (by decide : 70 ≤ 80)

/-- The minor term needs only the factorial comparison and a height-zero cube. -/
private theorem minorCostBelow {y N q d t u : ℕ} (room : 20 ≤ y)
    (order : ImportedBelow 0 y 0 N) (degree : ImportedBelow 0 y 0 d)
    (volume : ImportedBelow 0 y 0 u) :
    ImportedBelow 1 y 20 (kappa27_2 N q d t u) := by
  have oneSmall := tower_bound_of_le_two_pow_twenty (h := 0) room 1
  have two := tower_bound_of_le_two_pow_twenty (h := 1) room 2
  have sixtyFour := tower_bound_of_le_two_pow_twenty (h := 1) room 64
  have factorial : ImportedBelow 1 y 2 N.factorial :=
    (order.up.compare_rescaled_matrices order).of_le2 (Nat.factorial_le_pow N)
  have degreeCube := ((degree.add oneSmall).pow 3).up
  have volumeFactor := (volume.add oneSmall).up
  have minorScaling := ((sixtyFour.mul degreeCube).mul volumeFactor).mul order.up
  exact ((two.mul factorial).add minorScaling).mono (by decide : 13 ≤ 20)

/-- The fixed sum of the three witness costs, times their common prefactor,
fits the original height-one allowance 90. -/
theorem auxiliaryCostBelowTower (earlier : AuxiliarySlotEnvelopes) :
    AuxiliaryCostEnvelope (kappa23_2 kappa25_2 kappa26_2 kappa27_2) := by
  intro y N q d t u room order count degree exponent volume
  have rank := (earlier.rank room order exponent).up
  have denominator := earlier.approximationDenominator room order count degree exponent
  have weight := (earlier.maximumWeight room order count exponent).up
  have slots := earlier.controlSlots room order count exponent
  have one := tower_bound_of_le_two_pow_twenty (h := 1) room 1
  have four := tower_bound_of_le_two_pow_twenty (h := 1) room 4
  have archimedean := archimedeanCostBelow (u := u) room order degree denominator
  have finitePlace := finitePlaceCostBelow (u := u) room order degree rank weight slots
  have minor := minorCostBelow (q := q) (t := t) room order degree volume
  have prefactor := (((weight.add rank).add (denominator.mul degree.up)).add degree.up).add four
  have witnessCosts := ((archimedean.add finitePlace).add minor).add one
  exact (prefactor.mul witnessCosts).mono (by decide : 88 ≤ 90)

end AuxiliaryCostTowerTeaching
