/- Reading edition
Uses inverse Frobenius identities and Teichmüller expansions to approximate Witt
translations by products of actions, then establishes compatibility for embedded
coordinate pairs.
-/

import P.NumberFields.S.ShearEstimatesAndBlockTorusAssembly
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace WittTranslationApproximation

variable {p : ℕ} [Fact p.Prime]

theorem iterate_inv_frobenius_pow (j : ℕ) (s : PrimeFieldClosure p) :
    (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]

theorem iterate_frobenius_coeff2 (k j : ℕ) (x : ResidueClosureWittVectors p) :
    ((WittVector.frobenius : ResidueClosureWittVectors p →+* ResidueClosureWittVectors p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]

theorem inverse_frobenius_coeff_of_iterate {m D j : ℕ} (hj : j ≤ m) {x z : ResidueClosureWittVectors p}
    (hx : (WittVector.frobenius : ResidueClosureWittVectors p →+* ResidueClosureWittVectors p)^[D + m] x = z) :
    inverseIterateFrobenius D ((frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [inverseIterateFrobenius, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    iterate_frobenius_coeff2, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, iterate_inv_frobenius_pow]

theorem zmod_prime_pow_val_cast {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : ResidueClosureWittVectors p) =
    (p : ResidueClosureWittVectors p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem is_frame_pair_row5 [NeZero p] (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [pairRow] at h0

variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ξ : WittFrameCombination W n}
  {V : Bool → SampleDomain → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → GradingRep W.M}

theorem approx_teichmuller_sum_action (hU : TorusTranslationApproximation ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × PrimeFieldClosure p)) (y : ResidueClosureWittVectors p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (unitAction2 (l.map fun q => conjugatedTorusPair L D q.1 (inverseIterateFrobenius D q.2)).prod • ξ V
        (pairRow y) a)
      (ξ V (pairRow (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using ControlledApprox.refl2 _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hDFirst hDSecond
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : ResidueClosureWittVectors p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hDFirst.smul _).trans hDSecond

end WittTranslationApproximation

open WittTranslationApproximation in
theorem witt_translation_approximation : WittTranslationApproximation := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PrimeFieldClosure p := fun j => (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := approx_teichmuller_sum_action hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : ResidueClosureWittVectors p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : ResidueClosureWittVectors p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_prime_pow_val_cast j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : ResidueClosureWittVectors p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have hXiEq : ξ V (pairRow (y + z)) a =
      ξ V (pairRow (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : ResidueClosureWittVectors p) ^ i)) a := by
    refine hT.congr V _ _ a hV (is_frame_pair_row5 _) fun _ b => ?_
    cases b
    · simp [pairRow]
    · simpa [pairRow, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [hXiEq, ← sum_eq]
  convert hD using 3
  rw [wittTorusProduct, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, inverse_frobenius_coeff_of_iterate (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p o : ℕ}

private theorem coord_pair_zero_nondegenerate [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    Uniform2 (fun ω b => shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 b ω) := by
  have h := (coord_forms_nondegenerate (ι := ι) (1 : LinearGroup p o) 2).comp
    (PrimeCoordinates.uniform_fibers_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [shearedPair, PrimeCoordinates.survives, Equiv.arrowCongr, finTwoEquiv]

private theorem update_coord_pair_eq_shear (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => coordForm ι (basisVector k.toNat : LevelVector p o)) false
      (coordForm ι (∑ k : Bool, (if k then z else 1) • basisVector k.toNat : LevelVector p o)) =
      shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, coordForm, PrimeCoordinates.linear_form_add, PrimeCoordinates.linear_form_smul]
  cases b <;> simp [shearedPair, add_comm]

private theorem linear_combo_pair_eq_to_family_sum (z : ZMod (p ^ (o + 1))) :
    linearCombo (basisVector 0 + z • basisVector 1 : LevelVector p o) (o + 1) =
             toFamily2 (∑ k : Bool, (if k then z else 1) • basisVector k.toNat : LevelVector p o) := by
  simp [linearCombo, toFamily2, add_comm]

theorem embedded_coord_pair_compatibility : EmbeddedCoordPairCompatibility := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨coord_pair_zero_nondegenerate ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, down2⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.slopeGrading z).map hφ := by
    refine GradingRep.ext ?_ ?_
    · rw [up]
      change _ = mapFilt hφ (X.slopeGrading z).up
      rw [TorusOrbits.slope_grading_up, mapFilt, val _ (.inl (linePoint_fg _ _)), linear_combo_pair_eq_to_family_sum]
      rfl
    · rw [down2]
      change _ = mapFilt hφ (X.slopeGrading z).down2
      rw [TorusOrbits.slope_grading_down, mapFilt, val _ (.inr (cofinite_hyp _ _))]
      rfl
  rw [← hNX, ← update_coord_pair_eq_shear ι z]
  exact hN

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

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
  have hUnitMatrixSum : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0 β ω) =
      fun _ => coordForm ι (basisVector 0 : LevelVector p o) := by
    funext α ω
    simp [shearedPair]
  have hframe : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hPull := hξ.2.pull (A := Unit) (σ := Unit)
    (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (embedded_pair_zero_nondegenerate ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hUnitMatrixSum α) ω]; exact hE) hframe
  have hOneMul : (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → ResidueClosureWittVectors p) = pairRow 0 := by
    ext _ b
    cases b <;> simp [pairRow]
  have hbase : ξ (fun _ : Unit => coordForm ι (basisVector 0 : LevelVector p o)) (1 : Matrix Unit Unit (ResidueClosureWittVectors p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (indicatorWeight U) (o + 1) (o + 1) (coordForm ι (basisVector 0 : LevelVector p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.weightedGeneratorSum_single ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → SampleDomain → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) (Pi.single ((), Fin.last o) 1)) hUnitMatrixSum.symm).trans
        (hPull.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (ResidueClosureWittVectors p) =>
    ξ (shearedPair (coordForm ι (basisVector 0 : LevelVector p o)) (coordForm ι (basisVector 1 : LevelVector p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) hOneMul

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

section Blocks
open AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Dg : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : withinBounds p (indicatorWeight U) lam)
include ok

private theorem smul_extended_rep_linear_combo {m : ℕ} (ι : ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.extendedRep (indicatorWeight U) lam ι (linearCombo a i) =
        S.G (indicatorWeight U) (m + 1) i (rename2 g (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

private theorem gram_extended_rep_eq_zero_of_disjoint {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : Condition p m}
    {N' : Condition p m'}
    (hN : isTame N) (hN' : isTame N') : pairing2 (S.extendedRep (indicatorWeight U) lam ι N) (S.extendedRep (indicatorWeight U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.extendedRep_polar_supported ok hN
  let ⟨_, _, hOnOther⟩ := S.extendedRep_polar_supported ok hN'
  PrimeCoordinates.gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids h _ _ _ _) (S.extendedRep_polar_supported ok hN).1 on hOnOther

variable [NeZero p]

private theorem generator_eq_single_step_of_le {m n : ℕ} (hm : m < n) {L : SampleDomain → ZMod (p ^ n)}
    (hL : Uniform2 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicatorWeight U) (m + 1) (i + 1) (PrimeCoordinates.reduce2 p (m + 1) ∘ L) =
      S.trivial_of_quartic_vanish (indicatorWeight U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.weightedGeneratorSum_single ok.pf hL, ← S.generator_up (Nat.succ_le_succ hi) hm]

private def blockDataOfDisjointEmbeddings {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → SampleDomain → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : PrimeCoordinates.RenamingGroup)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, rename2 g (PrimeCoordinates.coord2 (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        PrimeCoordinates.reduce2 p (j β + 1) ∘ E (β, b))
    (Ω : σ → FiniteRankModel.{0} (PrimeFieldClosure p)) (X : ∀ β, TorusOrbits (j β) (Ω β) (logInner p (indicatorWeight U) (indicatorWeight U)))
    (φ : ∀ β, (Ω β).toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : ∀ β, FiniteRankModel.PreservesDim (φ β))
    (e : ∀ β N, isTame N → FiniteRankModel.mapFiltration (φ β) (hφ β Unit) ((X β).ζ N) = S.extendedRep (indicatorWeight U) lam (ι β) N) :
    BlockData (S.trivial_of_quartic_vanish (indicatorWeight U) n) (logInner p (indicatorWeight U) (indicatorWeight U)) j E :=
  have val : ∀ β N, isTame N → FiniteRankModel.mapFiltration ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.hActDim g)) Unit)
      ((X β).ζ N) =
      g • S.extendedRep (indicatorWeight U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), size2 := fun β => (hφ β).comp (W.hActDim g)
    trace_zero_on_real_span := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', inner_smul_smul2]
      exact gram_extended_rep_eq_zero_of_disjoint S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    shiftValue := fun β y i hi => by
      rw [val β _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo S ok _ g (basis_image_zero_add_smul_one _) (Nat.succ_le_succ hi),
        ← generator_eq_single_step_of_le S ok (hj β) (nondegenerate_sheared_pair_first hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [coordForm, linear_form_add, linear_form_smul, linear_form_single_one, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        PrimeCoordinates.reduce_add (hj β), PrimeCoordinates.reduce_mul (hj β), Z, X]
    unitValue := fun β i hi => by
      rw [val β _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo S ok _ g basis_image_one_vector (Nat.succ_le_succ hi),
        ← generator_eq_single_step_of_le S ok (hj β) (nondegenerate_pair_second hE β) hi, coordForm, linear_form_single_one, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem is_frame_pair_row5 (z : ResidueClosureWittVectors p) : IsFrame2 (pairRow z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [pairRow] at this

private theorem blockPairRow_isFrame {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : ResidueClosureWittVectors p) :
    IsFrame2 (blockPairRow β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [blockPairRow] at this

private def pairSelectionMatrix3 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem residueBasisMatrix_mul_blockSelector {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : ResidueClosureWittVectors p) :
    pairRow z * (pairSelectionMatrix3 β).map (Int.cast : ℤ → ResidueClosureWittVectors p) = blockPairRow β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, pairRow, blockPairRow, pairSelectionMatrix3, h]

private theorem sum_pair_selection_matrix_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → SampleDomain → ZMod q)
    (b : Bool) (ω : SampleDomain) : ∑ α, ((pairSelectionMatrix3 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [pairSelectionMatrix3]

end Action

theorem block_torus_of_uniform_models : BlockTorusOfUniformModels := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree hAgreeAux ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_injective_variable_code hj hE
  choose Ω X φ hφ e using fun β => S.exists_equivariant_realization hU hI ok (j β) (ι β)
  refine ⟨blockDataOfDisjointEmbeddings S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨hFullLevel, hFullSpec⟩ := full (j β)
  obtain ⟨c, hc⟩ := hAgreeAux (j β) hFullLevel (ι β) (Ω β) (X β) (φ β) (hφ β) hFullSpec (e β) z
  have hLevelProp : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (j β + 1) (E α ω) := nondegenerate_coord_reduction hE fun _ => hj β
  have hLevelPropPair : Uniform2 fun ω b => PrimeCoordinates.reduce2 p (j β + 1) (E (β, b) ω) :=
    hLevelProp.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hBoundaryAtZero : ∀ b ω, shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b
      (g.1.symm ω) =
      PrimeCoordinates.reduce2 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [shearedPair, coordForm, PrimeCoordinates.linear_form_single_one] using this
  have hV0 : Uniform2 fun ω b => shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β)))
      (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b ω := by
    convert hLevelPropPair.rename2 g⁻¹ using 1
    funext ω b
    simp [← hBoundaryAtZero, Equiv.Perm.inv_def]
  have rhs : ξ E (blockPairRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • hFullLevel (shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β))) (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0) (pairRow z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (blockPairRow β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = hFullLevel (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) (blockPairRow β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ hFullLevel hξ hFullSpec E (blockPairRow β z) hE (blockPairRow_isFrame β z) trivial).symm
      _ = hFullLevel (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω))
          (pairRow z * (pairSelectionMatrix3 β).map (Int.cast : ℤ → ResidueClosureWittVectors p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [residueBasisMatrix_mul_blockSelector]
      _ = hFullLevel (fun b ω => ∑ α, ((pairSelectionMatrix3 β b α : ℤ) : ZMod (p ^ (j β + 1))) * PrimeCoordinates.reduce2 p (j β + 1)
          (E α ω))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hFullSpec.2.pull _ _ _ _ hLevelProp
              (by convert hLevelPropPair using 1; funext ω b; exact sum_pair_selection_matrix_mul β
                    (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) b ω) (is_frame_pair_row5 z)).symm
      _ = hFullLevel (fun b => rename2 g (shearedPair (coordForm (ι β) (basisVector 0 : LevelVector p (j β)))
          (coordForm (ι β) (basisVector 1 : LevelVector p (j β))) 0 b))
          (pairRow z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_pair_selection_matrix_mul β (fun α ω => PrimeCoordinates.reduce2 p (j β + 1) (E α ω)) b ω).trans
              (hBoundaryAtZero b ω).symm
      _ = _ := (hFullSpec.2.hEquivariant _ _ _ g hV0 (is_frame_pair_row5 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have hActDimMem := (approx_mapFilt_iff (W.hActDim g)).2 (hD x hx)
  rw [mapFilt_unitAction (W.hActDim g), map_wittTorusProduct _ _ (W.hActDim g)] at hActDimMem
  beta_reduce
  rw [rhs]
  exact hActDimMem

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
