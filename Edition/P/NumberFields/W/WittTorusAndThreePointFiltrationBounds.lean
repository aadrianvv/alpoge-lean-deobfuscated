/- Reading edition
Derives geometric approximation from Witt word congruence for odd primes and combines
endpoint estimates, generic separation and reflection symmetry to bound degree and finite
local pairings.
-/

import P.NumberFields.D.DepthWeightWitnessReductions
import P.CoordinateModels.T.TwistedBlockThreePointSymmetry

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.WittTorusCoordinateApproximation

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

private theorem tor_smul_eq_of_cancels_on_steps {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 (n.tor p D t) • y = y :=
  smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (h a) _

theorem map_filt_witt_torus_smul {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim φ) (D : ℕ)
    (x : ResidueClosureWittVectors p) (y : Ω.F) :
    mapFilt h (unitAction2 (wittTorusProduct X.slopeGrading D x) • y) =
        unitAction2 (wittTorusProduct (fun z => (X.slopeGrading z).map h) D x) • mapFilt h y := by
  rw [mapFilt_unitAction]
  congr 2
  rw [wittTorusProduct, wittTorusProduct, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_conjugatedTorusPair X.slopeGrading D h _ _)

private theorem teichmuller_neg_one_of_ne_two (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PrimeFieldClosure p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PrimeFieldClosure p) * WittVector.teichmuller p (-1 : PrimeFieldClosure p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PrimeFieldClosure p) - 1) *
      (WittVector.teichmuller p (-1 : PrimeFieldClosure p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : ResidueClosureWittVectors p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : PrimeFieldClosure p) = 0 := by linear_combination -c
    have hCastTwoZero : ((2 : ℕ) : PrimeFieldClosure p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at hCastTwoZero
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hCastTwoZero)
  · exact eq_neg_of_add_eq_zero_left h

theorem teichmuller_neg_of_ne_two (hp : p ≠ 2) (t : PrimeFieldClosure p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, teichmuller_neg_one_of_ne_two hp, neg_one_mul]

theorem inverse_frobenius_add_pow (D k : ℕ) (t : PrimeFieldClosure p) : inverseIterateFrobenius (D + k) t ^ p ^ k = inverseIterateFrobenius D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  rw [inverseIterateFrobenius, inverseIterateFrobenius, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem inverse_frobenius_pow (D : ℕ) (t : PrimeFieldClosure p) : inverseIterateFrobenius D t ^ p ^ D = t := by
  rw [inverseIterateFrobenius, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem witt_torus_teichmuller_eq_pair (D : ℕ) (t : PrimeFieldClosure p) :
    wittTorusProduct X.slopeGrading D (WittVector.teichmuller p (inverseIterateFrobenius (D + m) t)) =
            conjugatedTorusPair X.slopeGrading D 1 (inverseIterateFrobenius D t) := by
  rw [wittTorusProduct, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      inverse_frobenius_add_pow]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugatedTorusPair_zero]

theorem tensor_pow_half_pair_eq_torus_smul (D : ℕ) (τ : PrimeFieldClosure p) :
    X.scale2 D [((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1), -τ)] =
      unitAction2 (conjugatedTorusPair X.slopeGrading D 1 τ) • X.ζ (toFamily2 (basisVector 0)) := by
  rw [TorusOrbits.torusPair_eq_signed_shears, one_mul, TorusOrbits.scale2, TorusOrbits.levelProduct]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem tensor_pow_singleton_basis_one (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.scale2 D [(basisVector 1, (t : PrimeFieldClosure p))] = unitAction2 ((X.coordGrading 0).tor p D t)⁻¹ • X.ζ (toFamily2 (basisVector 0 + basisVector 1)) := by
  have hk : (X.coordGrading 0).CancelsOnSteps (X.coordGrading 0).up := (X.gradingOf_cancels _ _).1
  rw [TorusOrbits.scale2, TorusOrbits.levelProduct]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [TorusOrbits.indicatorWeight, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.coordGrading_up, tor_smul_eq_of_cancels_on_steps hk, X.coordGrading_up, X.action_smul_zeta _ (.inl (Submodule.fg_span_singleton _)), modularAction_span_singleton,
      transvectionElem_apply]
  congr 3
  simp

private theorem prime_pow_dvd_val_sub_sub_of_eq_zero {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : ResidueClosureWittVectors p) ^ k ∣ (x.val : ResidueClosureWittVectors p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : ResidueClosureWittVectors p), ?_⟩
  have e := congrArg (Int.cast : ℤ → ResidueClosureWittVectors p) hc
  push_cast at e
  exact e

theorem half_pair_word_congruent_single (hp : p ≠ 2) (t : PrimeFieldClosure p) :
    (teichmullerWordSum [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVector 1 : LevelVector p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1), -t)]).CompatibleOrder
      (m + 1) (teichmullerWordSum [((basisVector 1 : LevelVector p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have hTwoCoprimePow : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 hTwoCoprimePow).isUnit
  intro l
  simp only [teichmullerWordSum, liftLevelVector, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    teichmuller_neg_of_ne_two hp, neg_mul]
  have d := prime_pow_dvd_val_sub_sub_of_eq_zero (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1 : LevelVector p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1) : LevelVector p m) l) (z := (basisVector 1 : LevelVector p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (basisVector 1 : LevelVector p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem family_inf_eq_bot_of_one_zero {u v : LevelVector p m} {i : ℕ} (hu : u i = 1) (hWitness : v i = 0) :
    toFamily2 u ⊓ toFamily2 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hWitness, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem zeta_sup_eq_box_sum_of_coord_one_zero {u v : LevelVector p m} {i : ℕ} (hu : u i = 1) (hWitness : v i = 0) :
    X.ζ (toFamily2 u ⊔ toFamily2 v) = X.ζ (toFamily2 u) ⊞₂ X.ζ (toFamily2 v) := by
  rw [X.additionLawsExistIff.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    family_inf_eq_bot_of_one_zero hu hWitness, X.additionLawsExistIff.bot, box_zero]

theorem constrained_value_eq_box_sum {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    TwistedBlockOrbits.constrainedValue X a b s = X.ζ (toFamily2 (basisVector a + s • basisVector b)) ⊞₂ X.ζ
        (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector b)) := by
  rw [TwistedBlockOrbits.constrainedValue, twistedBlock, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact zeta_sup_eq_box_sum_of_coord_one_zero X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem basis_three_point_limit_zero {a b : ℕ} (h : a ≠ b) :
    TwistedBlockOrbits.basisThreePointLimit X a b ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    TwistedBlockOrbits.constrainedValue X a b 0 ⊞₂ (TwistedBlockOrbits.pairGrading X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := exists_basis_images_zero_one (p := p) (m := m) h
  have fib := X.additionLawsExistIff.fibre_property g 0
  rw [TwistedBlockOrbits.skewLattice_eq_twistedBlock h₀ h₁, TwistedBlockOrbits.skewLattice_eq_twistedBlock h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, box_comm,
    ← TwistedBlockOrbits.pairGrading_up X h] at fib
  have zero : embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PrimeFieldClosure p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PrimeFieldClosure p)))
  rwa [zero] at fib

theorem fin_coord_zero_eq_basis_box : TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    X.ζ (toFamily2 (basisVector 0)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 1)) := by
  have e := (TwistedBlockOrbits.pairGrading X 0 1).of_equiv2.field_point_ext_of_base_change (TwistedBlockOrbits.pairGrading_cancels_finCoord X zero_ne_one _)
    (TwistedBlockOrbits.pairGrading_cancels_constrainedValue X zero_ne_one 0)
        ((TwistedBlockOrbits.basis_limit_eq_finCoord_add_up X zero_ne_one _).symm.trans (basis_three_point_limit_zero X zero_ne_one))
  rw [e, constrained_value_eq_box_sum X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem twisted_block_one_swap : (twistedBlock 0 0 1 1 : Condition p m) = twistedBlock 0 1 0 1 := by
  have key : ∀ a b : ℕ, (twistedBlock 0 a b 1 : Condition p m) ≤ twistedBlock 0 b a 1 := fun a b => by
    simp only [twistedBlock, pow_zero, one_smul, zero_add, pow_one]
    have e : (basisVector a + basisVector b : LevelVector p m) = basisVector b + basisVector a := add_comm _ _
    have hm : (p • basisVector b : LevelVector p m) = p • (basisVector b + basisVector a) + -(p • basisVector a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem constrained_value_one_swap : TwistedBlockOrbits.constrainedValue X 0 1 1 = TwistedBlockOrbits.constrainedValue X 1 0 1 := by
  rw [TwistedBlockOrbits.constrainedValue, TwistedBlockOrbits.constrainedValue, twisted_block_one_swap]

private theorem basis_limit_infty_eq_swap_zero : TwistedBlockOrbits.basisThreePointLimit X 0 1 ∞ =
    TwistedBlockOrbits.basisThreePointLimit X 1 0 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (PrimeFieldClosure p)) = (0 : PrimeFieldClosure p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (threePoints p).image (γ • ·) = threePoints p := by
    simp only [threePoints, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [TwistedBlockOrbits.basisThreePointLimit, TwistedBlockOrbits.basisThreePointLimit, TwistedBlockOrbits.threePointLimit, TwistedBlockOrbits.threePointLimit,
    ← supportFiberLimit_GL_invariant p _ (threePointFun _ _ _) ∞ γ, nodes, e]
  refine supportFiberLimit_congr p _ _ _ _ (TwistedBlockOrbits.forall_mem_threePoints_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, TwistedBlockOrbits.projectiveTriple_infty, TwistedBlockOrbits.projectiveTriple_zero]
  · rw [inv_smul_eq_iff.2 e₁.symm, TwistedBlockOrbits.projectiveTriple_one, TwistedBlockOrbits.projectiveTriple_one, constrained_value_one_swap]
  · rw [inv_smul_eq_iff.2 e₀.symm, TwistedBlockOrbits.projectiveTriple_zero, TwistedBlockOrbits.projectiveTriple_infty]

theorem fin_coord_infty_eq_basis_box : TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ =
    X.ζ (toFamily2 (basisVector 1)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0)) := by
  have hWitness : TwistedBlockOrbits.pairGrading X 1 0 = TwistedBlockOrbits.pairGrading X 0 1 := by
    simp only [TwistedBlockOrbits.pairGrading, TwistedBlockOrbits.selectedPoint, add_comm]
  have keep := TwistedBlockOrbits.pairGrading_cancels_constrainedValue X one_ne_zero 0
  have hAtOne := basis_three_point_limit_zero X one_ne_zero
  rw [hWitness] at keep hAtOne
  have e := (TwistedBlockOrbits.pairGrading X 0 1).of_equiv2.field_point_ext_of_base_change (TwistedBlockOrbits.pairGrading_cancels_finCoord X zero_ne_one _) keep
    ((TwistedBlockOrbits.basis_limit_eq_finCoord_add_up X zero_ne_one _).symm.trans ((basis_limit_infty_eq_swap_zero X).trans hAtOne))
  rw [e, constrained_value_eq_box_sum X one_ne_zero, zero_smul, add_zero]

private theorem inv_tor_smul_eq_of_cancels_on_steps {n : GradingRep Ω} {y : Ω.F} (h : n.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, tor_smul_eq_of_cancels_on_steps h]

theorem fin_coord_approx_of_word_congruence (hp : p ≠ 2) (hX : WordCongruenceApproximation X) (t : (PrimeFieldClosure p)ˣ) :
    HasGeometricApproximation p (fun D => unitAction2 (wittTorusProduct X.slopeGrading D
        (WittVector.teichmuller p (inverseIterateFrobenius (D + m) (t : PrimeFieldClosure p)))) •
        X.ζ (toFamily2 (basisVector 0)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 1)))
            (TwistedBlockOrbits.orbitPoint2 X 0 1 (t : PrimeFieldClosure p)) := by
  have hZetaCondition : (X.coordGrading 0).CancelsOnSteps (X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 1))) := by
    rw [← X.base_grading_zero]
    exact X.baseGrading_cancels 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVector 1 : LevelVector p m), (t : PrimeFieldClosure p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1), -(t : PrimeFieldClosure p))] [((basisVector 1 : LevelVector p m), (t : PrimeFieldClosure p))] (by simp)
        (by simp)
    (half_pair_word_congruent_single hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have hOrbitApplied := controlled_limit_inverse_torus (TwistedBlockOrbits.coord_up_law_singleton_zero X 0) (TwistedBlockOrbits.finCoord_one X zero_ne_one) D
      (inverseFrobeniusUnit D t)
  have e : ((inverseFrobeniusUnit D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) = inverseIterateFrobenius D t := rfl
  have hR : unitAction2 ((X.coordGrading 0).tor p D (inverseFrobeniusUnit D t))⁻¹ • TwistedBlockOrbits.constrainedValue X 0 1 1 =
      X.scale2 D [((basisVector 1 : LevelVector p m), ((inverseFrobeniusUnit D t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p))] ⊞₂ X.ζ
          (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 1)) := by
    rw [constrained_value_eq_box_sum X zero_ne_one, one_smul, ValPreservingAut.smul_box, inv_tor_smul_eq_of_cancels_on_steps hZetaCondition, tensor_pow_singleton_basis_one]
  rw [e, inverse_frobenius_pow, hR] at hOrbitApplied
  have hw : X.scale2 D (inverseFrobeniusWord D [((2⁻¹ : ZMod (p ^ (m + 1))) • (basisVector 1 : LevelVector p m), (t : PrimeFieldClosure p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • basisVector 1), -(t : PrimeFieldClosure p))]) =
      unitAction2 (wittTorusProduct X.slopeGrading D (WittVector.teichmuller p (inverseIterateFrobenius (D + m) (t : PrimeFieldClosure p)))) • X.ζ
          (toFamily2 (basisVector 0)) := by
    rw [witt_torus_teichmuller_eq_pair, ← tensor_pow_half_pair_eq_torus_smul]
    simp [inverseFrobeniusWord, inverseIterateFrobenius]
  rw [hw] at hD
  have key := (hD.box (ControlledApprox.refl2 (X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 1))) le_rfl)).trans
      hOrbitApplied.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.WittTorusCoordinateApproximation

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.ThreePointModelBounds

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

abbrev saturated_of_lift_base : PrimeCoordinates.FrobeniusProjectiveFiltration p Ω :=
  projectiveLimit p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)

theorem model_generic_fiber_eq_star (s : OnePoint (PrimeFieldClosure p)) : (saturated_of_lift_base X).eval2 s = TwistedBlockOrbits.orbitPoint2 X 0 1 s := generic_fiber_projective_limit p _ _ s

private theorem three_points_card : (threePoints p).card = 3 := by
  classical
  simp [threePoints]

private theorem sum_three_points (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ threePoints p, f v = f ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f
        ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) + f ∞ := by
  classical
  simp [threePoints, Finset.sum_insert, add_assoc]

theorem norm_sq_le_pairing_away_zero_one (t : PrimeFieldClosure p) (hScalarCondition : t ≠ 0) (hOneLeT4 : t ≠ 1) :
    norm2 (saturated_of_lift_base X) ^ 2 ≤ (saturated_of_lift_base X).localPairing (t : PrimeFieldClosure p) ((saturated_of_lift_base X).eval2 (t : PrimeFieldClosure p)) := by
  have hs : ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ∉ threePoints p := by simp [threePoints, hScalarCondition, hOneLeT4]
  have := gram_div_le_local_pairing p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)
      (by rw [three_points_card]; norm_num)
    hs 1 (by rw [three_points_card]; norm_num) one_ne_zero (saturated_of_lift_base X)
  rw [inner_self, NNReal.coe_one, div_one, inv_one, one_smul, ← generic_fiber_projective_limit] at this
  exact this

private theorem three_local_pairings_sub_degree_eq_norm_sq :
    (saturated_of_lift_base X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up + (saturated_of_lift_base X).localPairing
        ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
        (TwistedBlockOrbits.constrainedValue X 0 1 1) + (saturated_of_lift_base X).localPairing ∞ (X.coordGrading 0).down2 - (saturated_of_lift_base X).degree4 =
            norm2 (saturated_of_lift_base X) ^ 2 := by
  have H := (projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).eq
  rw [LocalModels.ProjectiveFiltration.filtrationScore, sum_three_points, TwistedBlockOrbits.projectiveTriple_zero, TwistedBlockOrbits.projectiveTriple_one,
      TwistedBlockOrbits.projectiveTriple_infty] at H
  exact H

private theorem pairing_one_le_norm_sq :
    (saturated_of_lift_base X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (TwistedBlockOrbits.constrainedValue X 0 1 1) ≤ norm2 (saturated_of_lift_base X) ^ 2 := by
  have h := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (TwistedBlockOrbits.constrainedValue X 0 1 1)
  have fib : (saturated_of_lift_base X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = TwistedBlockOrbits.constrainedValue X 0 1 1 := by
    rw [model_generic_fiber_eq_star]; exact TwistedBlockOrbits.finCoord_one X zero_ne_one
  have n := LocalModels.ProjectiveFiltration.normFromZero_genericFiber (saturated_of_lift_base X) ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
  rw [fib] at h n
  rwa [inner_self, n] at h

theorem degree_le_of_endpoint_gram_sum (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ) : (saturated_of_lift_base X).degree4 ≤ κ := by
  have e := three_local_pairings_sub_degree_eq_norm_sq X
  have h0 := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up
  have hinf := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ∞ (X.coordGrading 0).down2
  rw [model_generic_fiber_eq_star] at h0 hinf
  linarith [pairing_one_le_norm_sq X]

theorem le_degree_of_generic_gram_gap (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm2 (saturated_of_lift_base X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p))
          (TwistedBlockOrbits.orbitPoint2 X 0 1 (b : PrimeFieldClosure p))) :
    κ ≤ (saturated_of_lift_base X).degree4 := by
  obtain ⟨a, b, hab, ha0, haNeOne, hbNeZero, hb1, hk⟩ := hgen
  have fin : (saturated_of_lift_base X).HasFiniteDegree2 :=
    (projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).fin
  rw [← model_generic_fiber_eq_star, ← model_generic_fiber_eq_star] at hk
  have hActionEq := local_pairing_pair_sub_degree_le_gram p (a := ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (b := ((b : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
    (by simpa using hab) ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p)) ((saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p)) fin
  have hNormSqA := norm_sq_le_pairing_away_zero_one X a ha0 haNeOne
  have hNormSqB := norm_sq_le_pairing_away_zero_one X b hbNeZero hb1
  have box := LocalModels.ProjectiveFiltration.local_pairing_add_limit_le (saturated_of_lift_base X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) 0
    ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p) ⊞₂ (saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p))
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left, zero_add, box_comm 0, box_zero] at box
  have hBoxA := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ((a : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p) ⊞₂ (saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p))
  have self := MetricCone2.gram_box_self_right ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p)) ((saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p))
  have hNormEq : norm2 ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p)) = norm2 (saturated_of_lift_base X) := LocalModels.ProjectiveFiltration.normFromZero_genericFiber _ _
  have c1 := inner_comm (saturated_of_lift_base X) (LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p)
    ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p) ⊞₂ (saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p)))
  have c2 := inner_comm ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p) ⊞₂ (saturated_of_lift_base X).eval2 (b : PrimeFieldClosure p))
      ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p))
  have hNormSqEq : norm2 ((saturated_of_lift_base X).eval2 (a : PrimeFieldClosure p)) ^ 2 = norm2 (saturated_of_lift_base X) ^ 2 := by rw [hNormEq]
  linarith

theorem norm_sq_le_pairing_one_of_bounds (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ) (third_joint_of_generation_and_bounds : κ ≤ (saturated_of_lift_base X).degree4) :
    norm2 (saturated_of_lift_base X) ^ 2 ≤
      (saturated_of_lift_base X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
          ((saturated_of_lift_base X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := three_local_pairings_sub_degree_eq_norm_sq X
  have h0 := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (X.coordGrading 0).up
  have hinf := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (saturated_of_lift_base X) ∞ (X.coordGrading 0).down2
  rw [model_generic_fiber_eq_star] at h0 hinf
  rw [model_generic_fiber_eq_star, TwistedBlockOrbits.finCoord_one X zero_ne_one]
  linarith

open Classical in
private def oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem one_sub_matrix_smul_coe (t : PrimeFieldClosure p) : (oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p)) • ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
    ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [oneSubMatrix, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem one_sub_matrix_smul_infty : (oneSubMatrix : GL (Fin 2) (PrimeFieldClosure p)) • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
  simp [oneSubMatrix, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem reflect_model_eq_pair_action
    (hinf : X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) :
    (saturated_of_lift_base X).changeCoordinates oneSubMatrix =
      (saturated_of_lift_base X).hom (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1))
          (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit) := by
  refine LocalModels.ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, one_sub_matrix_smul_infty, LocalModels.ProjectiveFiltration.generic_fiber_hom, model_generic_fiber_eq_star]; exact hinf.symm
  | coe t =>
    rw [LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, one_sub_matrix_smul_coe, LocalModels.ProjectiveFiltration.generic_fiber_hom, model_generic_fiber_eq_star, model_generic_fiber_eq_star]
    exact (TwistedBlockOrbits.reflection_smul_finCoord X zero_ne_one t).symm

open Classical in
private theorem pairing_zero_eq_one_of_reflection
    (hinf : X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) :
    (saturated_of_lift_base X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((saturated_of_lift_base X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) =
      (saturated_of_lift_base X).localPairing ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
          ((saturated_of_lift_base X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
  have e := reflect_model_eq_pair_action X hinf
  have hActZeroEqOne : (oneSubMatrix (p := p)) • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [one_sub_matrix_smul_coe, sub_zero]
  have ms := (LocalModels.ProjectiveFiltration.change_coordinates_pairing_formulas (saturated_of_lift_base X) (saturated_of_lift_base X) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
    ((saturated_of_lift_base X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (oneSubMatrix (p := p))).2.2
  have fib : (saturated_of_lift_base X).eval2 ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      FiniteRankModel.mapFiltration (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)
        ((saturated_of_lift_base X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) := by
    rw [← LocalModels.ProjectiveFiltration.generic_fiber_hom, ← e, LocalModels.ProjectiveFiltration.generic_fiber_change_coordinates, hActZeroEqOne]
  rw [hActZeroEqOne, e] at ms
  have key : LocalModels.ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (FiniteRankModel.mapFiltration (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1)) (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)
        ((saturated_of_lift_base X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
      ((saturated_of_lift_base X).hom (X.act.hom (TwistedBlockOrbits.pairReflection p m 0 1))
          (X.act.size2 (TwistedBlockOrbits.pairReflection p m 0 1) Unit)) =
      (saturated_of_lift_base X).localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ((saturated_of_lift_base X).eval2 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) :=
    LocalModels.ProjectiveFiltration.local_pairing_hom _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem basis_one_inf_p_basis_zero_eq_bot : toFamily2 (basisVector 1 : LevelVector p m) ⊓ toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : LevelVector p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem basis_one_inf_p_basis_sum_eq_bot : toFamily2 (basisVector 1 : LevelVector p m) ⊓ toFamily2
    ((p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : LevelVector p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem basis_one_sup_p_basis_sum_eq : toFamily2 (basisVector 1 : LevelVector p m) ⊔ toFamily2 ((p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1)) =
    toFamily2 (basisVector 1 : LevelVector p m) ⊔ toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • basisVector 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • basisVector 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • basisVector 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (basisVector 0 + basisVector 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem pair_reflection_fixes_infty
    (hinf : TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = X.ζ (toFamily2 (basisVector 1)) ⊞₂ X.ζ
        (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0))) :
    X.a (TwistedBlockOrbits.pairReflection p m 0 1) • TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ := by
  have fg := fun v : LevelVector p m => (Or.inl (Submodule.fg_span_singleton v) : isTame (toFamily2 v))
  rw [hinf, ValPreservingAut.smul_box, X.action_smul_zeta _ (fg _), X.action_smul_zeta _ (fg _), modularAction_span_singleton, modularAction_span_singleton, map_smul,
    TwistedBlockOrbits.pairReflection_basis_left zero_ne_one, TwistedBlockOrbits.pairReflection_basis_right zero_ne_one]
  have neg : toFamily2 (-basisVector 1 : LevelVector p m) = toFamily2 (basisVector 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (basisVector 1 : LevelVector p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.additionLawsExistIff.mod _ _ (fg _) (fg _), X.additionLawsExistIff.mod _ _ (fg _) (fg _), basis_one_inf_p_basis_zero_eq_bot, basis_one_inf_p_basis_sum_eq_bot,
      basis_one_sup_p_basis_sum_eq]

theorem model_degree_and_pairing_bounds
    (hinf : TwistedBlockOrbits.orbitPoint2 X 0 1 ∞ = X.ζ (toFamily2 (basisVector 1)) ⊞₂ X.ζ (toFamily2 ((p : ZMod (p ^ (m + 1))) • basisVector 0)))
    (hsum : pairing2 (X.coordGrading 0).up (TwistedBlockOrbits.orbitPoint2 X 0 1 ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) +
      pairing2 (X.coordGrading 0).down2 (TwistedBlockOrbits.orbitPoint2 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PrimeFieldClosure p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ norm2 (saturated_of_lift_base X) ^ 2 - pairing2 (TwistedBlockOrbits.orbitPoint2 X 0 1 (a : PrimeFieldClosure p))
          (TwistedBlockOrbits.orbitPoint2 X 0 1 (b : PrimeFieldClosure p))) :
    (saturated_of_lift_base X).HasFiniteDegree2 ∧ (saturated_of_lift_base X).degree4 ≤ κ ∧
      ∀ t : PrimeFieldClosure p, norm2 (saturated_of_lift_base X) ^ 2 ≤ (saturated_of_lift_base X).localPairing (t : PrimeFieldClosure p) ((saturated_of_lift_base X).eval2 (t : PrimeFieldClosure p)) := by
  have third_joint_of_generation_and_bounds := le_degree_of_generic_gram_gap X hgen
  refine ⟨(projective_limit_condition p (threePoints p) (threePointFun (X.coordGrading 0).up (TwistedBlockOrbits.constrainedValue X 0 1 1) (X.coordGrading 0).down2)).fin,
    degree_le_of_endpoint_gram_sum X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [pairing_zero_eq_one_of_reflection X (pair_reflection_fixes_infty X hinf)]
    exact norm_sq_le_pairing_one_of_bounds X hsum third_joint_of_generation_and_bounds
  by_cases h1 : t = 1
  · subst h1
    exact norm_sq_le_pairing_one_of_bounds X hsum third_joint_of_generation_and_bounds
  exact norm_sq_le_pairing_away_zero_one X t h0 h1

end Omega
end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.ThreePointModelBounds

end

end
