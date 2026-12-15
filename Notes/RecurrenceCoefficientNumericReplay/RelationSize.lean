import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants
import P.Roth.M.MultiIndexPresentationConstants
import Notes.RecurrenceCoefficientTowerTail.Frontier

/-!
Project 03 · P.M15024:208–223.
The presentation size is the eighth power of a long sum. Separate the
five original inputs, the basic shape of the presentation, the degree
trajectory, and the final height and index bounds. The eighth power is
taken once, after all four blocks are at height three.
-/

namespace RelationSizeTowerTeaching

open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open FixedK30TowerTeaching

attribute [local irreducible] ImportedBelow

/-- The earlier size bounds as they are used at the chosen presentation.
The degree at the last stage and the degree of its slot are separate terms. -/
structure PresentationTermsBelow (y N q d t u : ℕ) : Prop where
  wittLength : ImportedBelow 1 y 50 (ArithmeticCore.Roth2.Subspace2.wittLength N q t)
  rank : ImportedBelow 0 y 15 (rankBound2 N t)
  heightParameter : ImportedBelow 0 y 50 (heightParam2 N q d t)
  relationDegree : ImportedBelow 1 y 70 (ArithmeticCore.Roth2.Subspace2.relationDegree N q d t)
  denominator : ImportedBelow 1 y 70 (approxDenominator N q d t)
  maxWeight : ImportedBelow 0 y 50 (maxExponent2 N q t)
  degreeProduct : ImportedBelow 1 y 80 (ArithmeticCore.Roth2.Subspace2.degreeProduct N q d t)
  importedOrder : ImportedBelow 3 y 90 (ArithmeticCore.Roth2.Subspace2.importedOrder N q d t)
  degreeIncrement : ImportedBelow 3 y 100 (ArithmeticCore.Roth2.Subspace2.degreeIncrement N q d t u)
  finalDegree : ImportedBelow 3 y 120 (degreeSeq N q d t u (d + 1))
  finalSlot : ImportedBelow 3 y 130 (slotDegreeBound N q d t u (d + 1))
  heightCap : ImportedBelow 1 y 90 (ArithmeticCore.Roth2.Subspace2.heightCap N q d t)
  controlCount : ImportedBelow 1 y 25 (ArithmeticCore.Roth2.Subspace2.controlCount N q t)

private def baseInputs (N q d t u : ℕ) : ℕ := N + q + d + t + u

private def presentationShape (N q d t : ℕ) : ℕ :=
  wittLength N q t + rankBound2 N t + heightParam2 N q d t + relationDegree N q d t +
    approxDenominator N q d t + maxExponent2 N q t + degreeProduct N q d t

private def degreeTrajectory (N q d t u : ℕ) : ℕ :=
  importedOrder N q d t + degreeIncrement N q d t u + degreeSeq N q d t u (d + 1) +
    slotDegreeBound N q d t u (d + 1)

private def finalControl (N q d t : ℕ) : ℕ := heightCap N q d t + controlCount N q t + 10

/-- This is only an associative regrouping of the original definition. -/
private theorem totalSizeBlocks (N q d t u : ℕ) :
    totalSize N q d t u =
      (baseInputs N q d t u + presentationShape N q d t + degreeTrajectory N q d t u +
        finalControl N q d t) ^ 8 := by
  simp only [totalSize, baseInputs, presentationShape, degreeTrajectory, finalControl, Nat.add_assoc]

/-- Witt length and relation degree come from height one; all the
components of the presentation shape fit under a single height-three cap. -/
private theorem presentationShapeBelow {y N q d t u : ℕ}
    (terms : PresentationTermsBelow y N q d t u) :
    ImportedBelow 3 y 82 (presentationShape N q d t) := by
  have lengthAndRank := terms.wittLength.up.up.add terms.rank.up.up.up
  have withHeight := lengthAndRank.add terms.heightParameter.up.up.up
  have withRelation := withHeight.add terms.relationDegree.up.up
  have withDenominator := withRelation.add terms.denominator.up.up
  have withWeight := withDenominator.add terms.maxWeight.up.up.up
  exact withWeight.add terms.degreeProduct.up.up

/-- At the final index `d+1` the size counts both the sequence value
and the slot bound. The latter is defined using its predecessor. -/
private theorem degreeTrajectoryBelow {y N q d t u : ℕ}
    (terms : PresentationTermsBelow y N q d t u) :
    ImportedBelow 3 y 132 (degreeTrajectory N q d t u) := by
  have startAndStep := terms.importedOrder.add terms.degreeIncrement
  have throughLastStage := startAndStep.add terms.finalDegree
  exact throughLastStage.add terms.finalSlot

private theorem finalControlBelow {y N q d t u : ℕ} (room : 20 ≤ y)
    (terms : PresentationTermsBelow y N q d t u) :
    ImportedBelow 3 y 94 (finalControl N q d t) := by
  have ten := tower_bound_of_le_two_pow_twenty (h := 3) room 10
  exact (terms.heightCap.up.up.add terms.controlCount.up.up).add ten

/-- Put the four blocks together and only then take the eighth power. -/
theorem presentationSizeBelowTower {y N q d t u : ℕ} (room : 20 ≤ y)
    (order : ImportedBelow 0 y 0 N) (count : ImportedBelow 0 y 0 q)
    (degree : ImportedBelow 0 y 0 d) (exponent : ImportedBelow 0 y 0 t)
    (volume : ImportedBelow 0 y 0 u) (terms : PresentationTermsBelow y N q d t u) :
    ImportedBelow 3 y 150 (totalSize N q d t u) := by
  have inputs : ImportedBelow 3 y 8 (baseInputs N q d t u) :=
    (((order.up.up.up.add count.up.up.up).add degree.up.up.up).add exponent.up.up.up).add volume.up.up.up
  have shape := presentationShapeBelow terms
  have trajectory := degreeTrajectoryBelow terms
  have control := finalControlBelow room terms
  have beforePower := ((inputs.add shape).add trajectory).add control
  rw [totalSizeBlocks]
  exact (beforePower.pow 8).mono (by decide : 144 ≤ 150)

/-- Present the new size bound in the form needed by the two-budget frontier. -/
theorem relationSizeEnvelopeOfFields
    (earlier : ∀ {y N q d t u : ℕ}, 20 ≤ y → ImportedBelow 0 y 0 N → ImportedBelow 0 y 0 q →
      ImportedBelow 0 y 0 d → ImportedBelow 0 y 0 t → ImportedBelow 0 y 0 u →
      PresentationTermsBelow y N q d t u) :
    RelationSizeEnvelope totalSize := by
  intro y N q d t u room order count degree exponent volume
  exact presentationSizeBelowTower room order count degree exponent volume
    (earlier room order count degree exponent volume)

end RelationSizeTowerTeaching
