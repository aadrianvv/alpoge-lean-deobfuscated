/- Reading edition
Encodes Witt coefficients by signed pairs of shear parameters and uses their products to
prove uniform approximate additivity and compatibility with integer points for odd primes.
-/

module

public import P.CoordinateModels.S.SpliceProductTrivialization
public import P.CoordinateModels.W.WittVectorTorusProducts

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

private theorem exists_two_mul_mod_eq_one (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem inv_two_eq_cast_of_modEq {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem perfectRingFunctionResidueClosure (ι : Type) : PerfectRing (ι → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

private theorem witt_coeff_eq_of_cast_eq {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (PrimeFieldClosure p)).coeff j = (r : WittVector p (PrimeFieldClosure p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (PrimeFieldClosure p)) - r = (k : WittVector p (PrimeFieldClosure p)) * (p :
      WittVector p (PrimeFieldClosure p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem shear_preserves_hyp (a : ℕ) (u : LevelVector p m) : modularAction (transvectionElem a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : LinearGroup p m) a, (transvectionElem a u).1 v = v := fun v hWitness => by
    rw [transvectionElem_apply, mem_hyp_one_iff.1 hWitness, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hWitness => ⟨v, hWitness, fix v hWitness⟩
  rintro _ ⟨v, hWitness, rfl⟩
  exact (fix v hWitness).symm ▸ hWitness

private abbrev evalWittVector (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) : WittVector p (PrimeFieldClosure p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

private def signedShearPair (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → PrimeFieldClosure p) : IndexedLevelList p m ι :=
    [(c • basisVector 1, τ), (-(c • basisVector 1), -τ)]

private def wittShearWord (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : IndexedLevelList p m ι :=
  (List.ofFn fun j : Fin (m + 1) => signedShearPair p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem toFinsupp_signedShearPair (c : ℤ) (τ : ι → PrimeFieldClosure p) : toFinsupp2 (signedShearPair p m c τ) =
    scaleChain (c • (monoElt τ - monoElt (-τ))) (basisVector 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, scaleChain_add, scaleChain_single, scaleChain_single, neg_smul]
  simp [toFinsupp2, signedShearPair]

private theorem toFinsupp_flatten (l : List (IndexedLevelList p m ι)) : toFinsupp2 l.flatten = (l.map toFinsupp2).sum := by
  induction l with
  | nil => simp [toFinsupp2]
  | cons 𝔴 l ih => rw [List.flatten_cons, toFinsupp_append, ih, List.map_cons, List.sum_cons]

private theorem coeff_smul_vector_sum {J : Type} (s : Finset J) (χ : J → MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) :
    scaleChain (∑ j ∈ s, χ j) w = ∑ j ∈ s, scaleChain (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scaleChain_zero w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, scaleChain_add, ih]

private theorem toFinsupp_wittShearWord [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι →
    PrimeFieldClosure p) p] (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    toFinsupp2 (wittShearWord m h ξ) = scaleChain (wittLift (m + 1) h ξ) (basisVector 1) := by
  rw [wittShearWord, toFinsupp_flatten, List.map_ofFn, List.sum_ofFn, wittLift, coeff_smul_vector_sum]
  exact Finset.sum_congr rfl fun j _ => toFinsupp_signedShearPair _ _

namespace TorusOrbits
private theorem pencil_zero_eq_coordinate_grading : X.slopeGrading 0 =
    X.coordGrading 0 := by rw [slopeGrading, zero_smul, base_grading_zero]

private theorem shear_conjugate_torus (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a (transvectionElem 0 u) * unitAction2 ((X.coordGrading 0).tor p D t) * X.a (transvectionElem 0 (-u)) =
        unitAction2 ((X.affineLineGrading u).tor p D t) := by
  have lv : X.actGrading (transvectionElem 0 u) (X.affineLineGrading 0) = X.affineLineGrading u := by
    rw [X.limitSmul_baseGrading (shear_preserves_hyp 0 u) (u := u) (by rw [transvectionElem_apply]; simp)]
    simp
  rw [action_mul_torus, ← base_grading_zero, lv, mul_assoc, ← map_mul, ← transvectionElem_add, add_neg_cancel,
      transvectionElem_zero, map_one, mul_one]

theorem torusPair_eq_signed_shears (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : PrimeFieldClosure p) :
    unitAction2 (conjugatedTorusPair X.slopeGrading D w τ) =
    X.indicatorWeight 0 ((w * 2⁻¹) • basisVector 1) D τ * X.indicatorWeight 0 (-((w * 2⁻¹) • basisVector 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [conjugatedTorusPair, h, torusConjugate_zero]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : unitAction2 ((X.coordGrading 0).tor p D (Units.mk0 τ h)) * unitAction2 ((X.coordGrading 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      unitAction2 ((X.coordGrading 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : unitAction2 ((X.coordGrading 0).tor p D (Units.mk0 (-τ) h')) =
      unitAction2 ((X.coordGrading 0).tor p D (-1)) * unitAction2 ((X.coordGrading 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [conjugatedTorusPair, dite_eq_right h, torusReflectionPair, pencil_zero_eq_coordinate_grading,
      slopeGrading, indicatorWeight, indicatorWeight, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← shear_conjugate_torus]
  simp only [mul_assoc]
  rw [← mul_assoc (unitAction2 ((X.coordGrading 0).tor p D (Units.mk0 τ h))), quot]

private theorem signedShearPair_action {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    X.orbitAt (signedShearPair p m c τ) D i = unitAction2 (conjugatedTorusPair X.slopeGrading D w (τ i)) := by
  rw [torusPair_eq_signed_shears, hc, Int.cast_smul_eq_zsmul]
  simp [orbitAt, levelProduct, IndexedLevelList.at, signedShearPair]

private theorem flatten_action_eq_prod (l : List (IndexedLevelList p m ι)) (D : ℕ) (i : ι) :
    X.orbitAt l.flatten D i = (l.map fun 𝔴 => X.orbitAt 𝔴 D i).prod := by
  induction l with
  | nil => simp [orbitAt, levelProduct, IndexedLevelList.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, genericFiber_append, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem wittShearWord_action (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    X.orbitAt (wittShearWord m h ξ) D i = unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) := by
  rw [wittShearWord, flatten_action_eq_prod, wittTorusProduct, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.signedShearPair_action (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [inv_two_eq_cast_of_modEq hh]; push_cast; rfl) _ D i

section PerfectResidueFunctions
variable [CharP (ι → PrimeFieldClosure p) p] [PerfectRing (ι → PrimeFieldClosure p) p]
include hh

private theorem witt_action_add_coeff_approx (ξ : WittVector p (ι → PrimeFieldClosure p)) (χ : MulGroupRing (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D
        (evalWittVector ξ i)) • X.projectiveNumerator (scaleChain χ (basisVector 1)) D i)
      (X.projectiveNumerator (scaleChain (wittLift (m + 1) h ξ + χ) (basisVector 1))) := by
  simpa only [X.wittShearWord_action hh, toFinsupp_wittShearWord, scaleChain_add] using X.stable_action_add
      (wittShearWord m h ξ) (scaleChain χ (basisVector 1))

private theorem witt_action_up_approx (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D
        (evalWittVector ξ i)) • (X.slopeGrading 0).up) (X.projectiveNumerator (scaleChain (wittLift (m +
        1) h ξ) (basisVector 1))) := by
  simpa only [scaleChain_zero, projectiveNumerator_zero, add_zero, pencil_zero_eq_coordinate_grading,
      coordGrading_up] using X.witt_action_add_coeff_approx hh ξ 0

private theorem witt_sum_action_approx (hp : p ≠ 2) (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    UniformGeometricApprox p (fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector (ξ +
        ε) i)) • (X.slopeGrading 0).up)
      fun D i => unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ξ i)) •
          unitAction2 (wittTorusProduct X.slopeGrading D (evalWittVector ε i)) •
          (X.slopeGrading 0).up :=
  ((X.witt_action_up_approx hh (ξ + ε)).trans (X.packed_of_sub_mem_pow (wittLift_add_mem_pow hp hh ξ ε))).trans
    ((((X.witt_action_up_approx hh ε).smul _).trans (X.witt_action_add_coeff_approx hh ξ _)).symm)
end PerfectResidueFunctions

variable (hp : p ≠ 2)
include hp
theorem witt_add_defect_approx : UniformGeometricApprox p (ι := WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
    (fun D q => unitAction2 ((wittTorusProduct X.slopeGrading D q.2)⁻¹ *
        (wittTorusProduct X.slopeGrading D q.1)⁻¹ * wittTorusProduct X.slopeGrading D (q.1 +
        q.2)) • (X.slopeGrading 0).up)
    fun _ _ => (X.slopeGrading 0).up := by
  obtain ⟨h, hh⟩ := exists_two_mul_mod_eq_one hp (m + 1)
  have := perfectRingFunctionResidueClosure (p := p) (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p))
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) →
      PrimeFieldClosure p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) →
      PrimeFieldClosure p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, evalWittVector ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, evalWittVector ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have hMapAdd : ∀ q, evalWittVector (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.witt_sum_action_approx hh hp ξ ε).smul fun D q =>
      unitAction2 ((wittTorusProduct X.slopeGrading D q.2)⁻¹ *
      (wittTorusProduct X.slopeGrading D q.1)⁻¹)
  simp only [hξ, hε, hMapAdd, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem witt_int_action_approx_single (r : ℤ) :
    UniformGeometricApprox p (ι := Unit) (fun D _ => unitAction2 (wittTorusProduct X.slopeGrading D r) •
        (X.slopeGrading 0).up) fun _ _ => (X.slopeGrading r).up := by
  obtain ⟨h, hh⟩ := exists_two_mul_mod_eq_one hp (m + 1)
  have := perfectRingFunctionResidueClosure (p := p) Unit
  have key := (X.witt_action_up_approx hh (r : WittVector p (Unit → PrimeFieldClosure p))).trans
      (X.packed_of_sub_mem_pow (wittLift_intCast_mem_pow hp hh r))
  rw [scaleChain_single] at key
  simpa only [map_intCast, slopeGrading, Int.cast_smul_eq_zsmul] using key.trans (X.stable_projectiveNumerator_single _)

theorem witt_int_action_approx_uniform : UniformGeometricApprox p (ι := ℤ) (fun D z =>
    unitAction2 (wittTorusProduct X.slopeGrading D z) • (X.slopeGrading 0).up) fun _ z =>
    (X.slopeGrading z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine UniformGeometricApprox.of_finite_fibers2 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (UniformGeometricApprox.of_eq2 fun D z => ?_).trans (((X.witt_int_action_approx_single hp j.val).comp fun _ _ =>
      ()).trans (UniformGeometricApprox.of_eq2 fun D z => ?_))
  · rw [wittTorusProduct_eq_of_coeff_eq X.slopeGrading D (witt_coeff_eq_of_cast_eq (res z))]
  · rw [res z]
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
