/- Reading edition
Identifies the upper filtration of the mapped grading at zero with the embedded pair’s
Witt frame combination weighted only at the last digit.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem embedded_pair_zero_nondegenerate {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 b ω) := by
  have h := PrimeCoordinates.Uniform2.comp (coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p o) 2)
    (PrimeCoordinates.uniform_fibers_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [shearedPair, Equiv.arrowCongr, PrimeCoordinates.survives] <;> rfl

theorem embedded_pair_last_digit_agreement : EmbeddedPairLastDigitAgreement := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hUpEq : ((X.slopeGrading 0).map hφ).up = S.G (indicatorWeight U) (o + 1) (o + 1) (coordForm ι (basisVector 0 : LevelVector p o)) := by
    show mapFilt hφ (X.slopeGrading 0).up = _
    rw [X.slope_grading_up, zero_smul, add_zero]
    refine (hX _ (.inl (linePoint_fg _ _))).trans ?_
    rw [S.extendedRep_of_fg (linePoint_fg _ _), S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image le_rfl]
  rw [hUpEq]
  have hE : Uniform2 fun ω (_ : Unit) => coordForm ι (basisVector 0 : LevelVector p o) ω :=
    PrimeCoordinates.Uniform2.comp (nondegenerate_of_primitive basisVector_is_basis_image) (PrimeCoordinates.uniform_fibers_equiv (Equiv.funUnique Unit _).symm)
  have hMatrixSum : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 β ω) =
      fun _ => coordForm ι (basisVector 0 : LevelVector p o) := by
    funext α ω
    simp [shearedPair]
  have hframe : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hPull := hξ.2.pull (A := Unit) (σ := Unit)
    (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (embedded_pair_zero_nondegenerate ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hMatrixSum α) ω]; exact hE) hframe
  have hOneMul : (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → ResidueClosureWittVectors p) = pairRow 0 := by
    ext _ b
    cases b <;> simp [pairRow]
  have hbase : ξ (fun _ : Unit => coordForm ι (basisVector 0 : LevelVector p o)) (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) (Pi.single ((), Fin.last o) 1) =
      S.G (indicatorWeight U) (o + 1) (o + 1) (coordForm ι (basisVector 0 : LevelVector p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.weightedGeneratorSum_single ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → SampleDomain → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) (Pi.single ((), Fin.last o) 1)) hMatrixSum.symm).trans (hPull.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (ResidueClosureWittVectors p) =>
    ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0) w (Pi.single ((), Fin.last o) 1)) hOneMul

end ArithmeticCore.NumberFields.AuxiliaryEstimates
