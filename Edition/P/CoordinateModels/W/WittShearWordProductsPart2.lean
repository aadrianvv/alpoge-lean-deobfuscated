/- Reading edition
Builds shear words from Witt vector coefficients and an inverse of two modulo pⁿ for odd
p. Proves their projective numerators approximate torus products, giving additivity and
integer-point compatibility.
-/

module

public import P.CoordinateModels.T.TrivialityOfSplicedTransvectionChainsPart2
public import P.CoordinateModels.W.WittTorusProductExpansionPart2
import P.CoordinateModels.C.CentredProjectionsAndTransvectionGradingsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

private theorem exists_two_mul_mod_eq_one (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem inv_two_eq_cast_of_modEq {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem perfectRingFunctionResidueClosure (ι : Type) : PerfectRing (ι → PrimeFieldClosure p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

private theorem witt_coeff_eq_of_cast_eq {n : ℕ} {z r : ℤ}
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j = (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev evalWittVector (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) : WittVector p (PrimeFieldClosure p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

private def signedShearPair (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → PrimeFieldClosure p)  : IndexedLevelList p m ι :=
  [(c • basisVector 1, τ), (-(c • basisVector 1), -τ)]

private def wittShearWord (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : IndexedLevelList p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    signedShearPair p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem toFinsupp_signedShearPair (c : ℤ) (τ : ι → PrimeFieldClosure p) :
    toFinsupp2 (signedShearPair p m c τ) = scaleChain (c • (monoElt τ - monoElt (-τ))) (basisVector 1) := by
  rw [smul_sub, sub_eq_add_neg, scaleChain_add, scaleChain_neg, scaleChain_single, scaleChain_single]
  simp [toFinsupp2, signedShearPair]

private theorem toFinsupp_flatten (l : List (IndexedLevelList p m ι)) : toFinsupp2 l.flatten = (l.map toFinsupp2).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [toFinsupp_append, ih]

private theorem toFinsupp_wittShearWord [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p] (h : ℤ)
    (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    toFinsupp2 (wittShearWord m h ξ) = scaleChain (wittLift (m + 1) h ξ) (basisVector 1) := by
  rw [wittShearWord, toFinsupp_flatten, List.map_ofFn, List.sum_ofFn, wittLift]
  refine (Finset.sum_congr rfl fun j _ => toFinsupp_signedShearPair _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (scaleChain · (basisVector 1 : LevelVector p m)) (scaleChain_add · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (monoElt (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - monoElt (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace TorusOrbits
private theorem pencil_zero_eq_coordinate_grading : X.slopeGrading 0 = X.coordGrading 0 := by
  rw [TorusOrbits.slopeGrading, zero_smul, X.base_grading_zero]

private theorem shear_conjugate_torus (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a (transvectionElem 0 u) * unitAction2 ((X.coordGrading 0).tor p D t) * X.a (transvectionElem 0 (-u)) =
      unitAction2 ((X.affineLineGrading u).tor p D t) := by
  rw [X.action_mul_torus, X.limitSmul_shear, mul_assoc, ← map_mul, ← transvectionElem_add, add_neg_cancel, transvectionElem_zero, map_one,
    mul_one]

theorem torusPair_eq_signed_shears (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : PrimeFieldClosure p) : unitAction2 (conjugatedTorusPair X.slopeGrading D w τ) =
    X.indicatorWeight 0 ((w * 2⁻¹) • basisVector 1) D τ * X.indicatorWeight 0 (-((w * 2⁻¹) • basisVector 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [conjugatedTorusPair_zero, torusConjugate_zero]
  have hn : -(t : PrimeFieldClosure p) = ((-1 * t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) := by simp
  have key : X.a (transvectionElem 0 ((w * 2⁻¹) • basisVector 1)) * (unitAction2 ((X.coordGrading 0).tor p D (-1)))⁻¹ *
      X.a (transvectionElem 0 (-((w * 2⁻¹) • basisVector 1))) = unitAction2 ((X.slopeGrading (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.shear_conjugate_torus _ D (-1)
  rw [hn, indicatorWeight, indicatorWeight, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    conjugatedTorusPair, dite_eq_right t.ne_zero, Units.mk0_val, torusReflectionPair, X.pencil_zero_eq_coordinate_grading]
  simp only [map_mul, map_inv, ← key]
  group

private theorem signedShearPair_action {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    X.orbitAt (signedShearPair p m c τ) D i = unitAction2 (conjugatedTorusPair X.slopeGrading D w (τ i)) := by
  rw [torusPair_eq_signed_shears, hc, Int.cast_smul_eq_zsmul]
  simp [orbitAt, levelProduct, IndexedLevelList.at, signedShearPair]

private theorem flatten_action_eq_prod (l : List (IndexedLevelList p m ι)) (D : ℕ) (i : ι) :
    X.orbitAt l.flatten D i = (l.map fun 𝔴 => X.orbitAt 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [genericFiber_append, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem wittShearWord_action (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    X.orbitAt (wittShearWord m h ξ) D i = unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) := by
  rw [wittShearWord, flatten_action_eq_prod, wittTorusProduct, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.signedShearPair_action (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [inv_two_eq_cast_of_modEq hh]; push_cast; rfl)]
  simp [evalWittVector]

section PerfectResidueFunctions
variable [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p]
include hh

private theorem witt_action_add_coeff_approx (ξ : WittVector p (ι → PrimeFieldClosure p)) (χ : MulGroupRing (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) • X.projectiveNumerator (scaleChain χ (basisVector 1)) D i)
      (X.projectiveNumerator (scaleChain (wittLift (m + 1) h ξ + χ) (basisVector 1))) := by
  simpa only [X.wittShearWord_action hh, toFinsupp_wittShearWord, scaleChain_add] using X.stable_action_add (wittShearWord m h ξ) (scaleChain χ (basisVector 1))

private theorem witt_action_up_approx (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) • (X.slopeGrading 0).up)
      (X.projectiveNumerator (scaleChain (wittLift (m + 1) h ξ) (basisVector 1))) := by
  simpa [scaleChain_zero, projectiveNumerator_zero, X.pencil_zero_eq_coordinate_grading, coordGrading_up] using X.witt_action_add_coeff_approx hh ξ 0

private theorem witt_sum_action_approx (hp : p ≠ 2) (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector (ξ + ε) i)) • (X.slopeGrading 0).up)
      fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) • unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ε i)) •
        (X.slopeGrading 0).up := by
  exact (X.witt_action_up_approx hh (ξ + ε)).trans <| (X.packed_of_sub_mem_pow (wittLift_add_mem_pow hp hh ξ ε)).trans <|
    (X.witt_action_add_coeff_approx hh ξ _).symm.trans
      ((X.witt_action_up_approx hh ε).smul fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i))).symm
end PerfectResidueFunctions

variable (hp : p ≠ 2)
include hp
theorem witt_add_defect_approx : UniformGeometricApprox p (ι := WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
    (fun D q => unitAction2 ((wittTorusProduct X.slopeGrading D q.2)⁻¹ * (wittTorusProduct X.slopeGrading D q.1)⁻¹ * wittTorusProduct X.slopeGrading D (q.1 + q.2)) •
      (X.slopeGrading 0).up)
    fun _ _ => (X.slopeGrading 0).up := by
  obtain ⟨h, hh⟩ := exists_two_mul_mod_eq_one hp (m + 1)
  haveI := perfectRingFunctionResidueClosure (p := p) (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, evalWittVector ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, evalWittVector ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have hExpEqPow2 : ∀ q, evalWittVector (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← evalWittVector, ← evalWittVector, e1, e2])
  refine (UniformGeometricApprox.of_eq2 fun D q => ?_).trans ((((X.witt_sum_action_approx hh hp ξ ε).smul fun D q =>
    unitAction2 ((wittTorusProduct X.slopeGrading D q.2)⁻¹ * (wittTorusProduct X.slopeGrading D q.1)⁻¹))).trans (UniformGeometricApprox.of_eq2 fun D q => ?_))
  · simp only [hExpEqPow2, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem witt_int_action_approx_single (r : ℤ) :
    UniformGeometricApprox p (ι := Unit) (fun D _ => unitAction2 (wittTorusProduct X.slopeGrading D r) • (X.slopeGrading 0).up)
      fun _ _ => (X.slopeGrading r).up := by
  obtain ⟨h, hh⟩ := exists_two_mul_mod_eq_one hp (m + 1)
  haveI := perfectRingFunctionResidueClosure (p := p) Unit
  have e : ∀ i : Unit, evalWittVector (r : WittVector p (Unit → PrimeFieldClosure p)) i = r := fun _ => map_intCast _ _
  have hExpEqPow2 : UniformGeometricApprox p (X.projectiveNumerator (scaleChain (r • monoElt 1) (basisVector 1))) fun _ (_ : Unit) => (X.slopeGrading r).up := by
    rw [scaleChain_single]
    exact (X.stable_projectiveNumerator_single _).trans (UniformGeometricApprox.of_eq2 fun _ _ => by rw [TorusOrbits.slopeGrading, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.witt_action_up_approx hh _).trans ((X.packed_of_sub_mem_pow (wittLift_intCast_mem_pow hp hh r)).trans hExpEqPow2)

theorem witt_int_action_approx_uniform : UniformGeometricApprox p (ι := ℤ) (fun D z => unitAction2 (wittTorusProduct X.slopeGrading D z) • (X.slopeGrading 0).up)
    fun _ z => (X.slopeGrading z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine UniformGeometricApprox.of_finite_fibers2 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (UniformGeometricApprox.of_eq2 fun D z => ?_).trans (((X.witt_int_action_approx_single hp j.val).comp fun _ _ => ()).trans
    (UniformGeometricApprox.of_eq2 fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [wittTorusProduct_eq_of_coeff_eq _ _ (witt_coeff_eq_of_cast_eq (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.slopeGrading w).up) (hj.trans hz.symm)
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
