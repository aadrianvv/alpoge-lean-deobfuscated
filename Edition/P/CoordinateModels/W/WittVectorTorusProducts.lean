/- Reading edition
Constructs products of conjugated torus operators from truncated Witt coordinates and
establishes graded coefficient expansions for the products and their inverses under a
common lower filtration.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions
import P.CoordinateModels.G.GradedPowerSeriesExpansions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → GradingRep M) (D : ℕ)

def torusReflectionPair (w : ZMod (p ^ n)) : (Compatibility M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def conjugatedTorusPair (w : ZMod (p ^ n)) (τ : K) : (Compatibility M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * torusReflectionPair L D w * (L 0).tor p D (Units.mk0 τ h)
def wittTorusProduct (ξ : WittVector p K) : (Compatibility M)ˣ :=
  (List.ofFn fun j : Fin n => conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem conjugatedTorusPair_zero (w : ZMod (p ^ n)) : conjugatedTorusPair L D w 0 = 1 := dite_eq_left rfl

theorem map_conjugatedTorusPair {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (w : ZMod (p ^ n)) (τ : K) :
    Units.map (liftEndo Φ).toMonoidHom (conjugatedTorusPair L D w τ) = conjugatedTorusPair (fun z => (L z).map h) D w τ := by
  unfold conjugatedTorusPair torusReflectionPair
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, GradingRep.map_tor _ h]

private def gradingInvariantSubalgebra : Subalgebra K (Compatibility M) where
  carrier := {x | (∀ φ, (∀ z, (L z).commutesWithCalc φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).IsCellSplit T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one2 T).smul a⟩

private theorem diagonal_mem_invariantSubalgebra (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).subst_computed_inputs f ∈
    gradingInvariantSubalgebra L :=
  ⟨fun _ h => (h z f).symm, fun _ h => GradingRep.stab_diagonal (h z) f⟩

private theorem mem_of_graded_blocks_mem {G : IntegerGrading M} (hπ : ∀ a, G.π a ∈ gradingInvariantSubalgebra L) (x : Compatibility M)
    (h : ∀ a b, G.π a * x * G.π b ∈ gradingInvariantSubalgebra L) : x ∈ gradingInvariantSubalgebra L := by
  refine ⟨fun φ hφ => GradedUnipotent.ext_blocks G fun a b => ?_, fun T hT => G.stab_of_stab_blocks fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem exists_graded_torus_pair_expansions (hL : ∀ z, (L z).down2 = (L 0).down2) : ∃ G : IntegerGrading M,
    (∀ i, G.π i = (L 0).prob p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, GradedPowerSeries.HasGradedExpansion G (gradingInvariantSubalgebra L)
        (fun τ => (conjugatedTorusPair L D w (τ j)).1) c) ∧
      ∃ c, GradedPowerSeries.HasGradedExpansion G (gradingInvariantSubalgebra L) (fun τ => (conjugatedTorusPair L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).exists_grading_of_opposite hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, hGradingSpec, -, hGradingTail⟩ := (L (w * 2⁻¹)).exists_grading_of_opposite hp D
  have hLowerTailEq : ∀ i, G'.lowerTail i = G.lowerTail i := fun i => by rw [lt, hGradingTail, hL]
  have hπ : ∀ a, G.π a ∈ gradingInvariantSubalgebra L := fun a => π a ▸ diagonal_mem_invariantSubalgebra L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.subst_computed_inputs fun i => (t : K) ^ i := fun t => (fn _).symm
  have tensorEval : ∀ (u : (Compatibility M)ˣ) (f : K → (Compatibility M)ˣ), u.1 ∈ gradingInvariantSubalgebra L →
      (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, GradedPowerSeries.HasGradedExpansion G (gradingInvariantSubalgebra L) (fun τ => (f (τ j)).1) c :=
          fun u f mem up diag f₀ f₁ => by
    refine GradedPowerSeries.exists_expansion_of_scaled_blocks (f := fun t =>
        (f t).1) (mem_of_graded_blocks_mem L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact GradedPowerSeries.one_block_eq_zero_pow_smul up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact GradedPowerSeries.conjugated_block_eq_pow_smul up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have hSMulSelf : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have hTorZero : ((L 0).tor p D (-1)).1 = G.subst_computed_inputs s := by simp only [tor, s]
  have hTorHalf : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.subst_computed_inputs s := by
    simp only [GradingRep.tor_val, hGradingSpec, s]
  have val : (torusReflectionPair L D w).1 = G'.subst_computed_inputs s *
      G.subst_computed_inputs s := by rw [torusReflectionPair, Units.val_mul, hTorZero, hTorHalf]
  have val' : (torusReflectionPair L D w)⁻¹.1 = G.subst_computed_inputs s * G'.subst_computed_inputs s := by
    rw [torusReflectionPair, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, hTorZero, hTorHalf]
  have mem₀ : G.subst_computed_inputs s ∈ gradingInvariantSubalgebra L := fn s ▸ diagonal_mem_invariantSubalgebra L 0 _
  have mem₁ : G'.subst_computed_inputs s ∈ gradingInvariantSubalgebra L := hGradingSpec s ▸ diagonal_mem_invariantSubalgebra L _ _
  have block : ∀ a b, G.π a * (torusReflectionPair L D w).1 * G.π b = s b • (G.π a * G'.subst_computed_inputs s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.subst_computed_inputs s), G.diagonal_mul_proj, mul_smul_comm]
  have hConj2 : ∀ a b, G.π a * (torusReflectionPair L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.subst_computed_inputs s *
      G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.proj_mul_diagonal, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine tensorEval (torusReflectionPair L D w) (conjugatedTorusPair L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h =>
      ?_) (fun a => ?_) (conjugatedTorusPair_zero L D w)
      fun t ht => dite_eq_right ht
    · rw [block, GradedPowerSeries.diagonal_block_eq_zero_of_lt hLowerTailEq s h, _root_.smul_zero]
    · rw [block, GradedPowerSeries.diagonal_block_eq_smul_proj hLowerTailEq, smul_smul, hSMulSelf, one_smul]
  · refine tensorEval (torusReflectionPair L D w)⁻¹ (fun t => (conjugatedTorusPair L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁)
      (fun a b h => ?_) (fun a => ?_)
      (by rw [conjugatedTorusPair_zero, inv_one]) fun t ht => ?_
    · rw [hConj2, GradedPowerSeries.diagonal_block_eq_zero_of_lt hLowerTailEq s h, _root_.smul_zero]
    · rw [hConj2, GradedPowerSeries.diagonal_block_eq_smul_proj hLowerTailEq, smul_smul, hSMulSelf, one_smul]
    · rw [conjugatedTorusPair, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem weightedCoeffBound_of_expansion {N : GradingRep M} {G : IntegerGrading M} (π : ∀ i, G.π i =
    N.prob p D i) {A : Subalgebra K (Compatibility M)}
    {F : (Fin n → K) → Compatibility M} {c : MvPowerSeries (Fin n) (Compatibility M)} (h : GradedPowerSeries.HasGradedExpansion G A F c)
    {f : WittVector p K → Compatibility M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    weightedCoeffBound N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, GradedPowerSeries.hom, Finset.sum_mul, smul_mul_assoc, wittMonomial] using h.poly _ a k

theorem wittTorusProduct_zero : wittTorusProduct L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugatedTorusPair_zero]
set_option linter.unusedSectionVars false in
theorem wittTorusProduct_eq_of_coeff_eq {ξ compositeMap : WittVector p K} (h : ∀ j < n, ξ.coeff j =
    compositeMap.coeff j) : wittTorusProduct L D ξ = wittTorusProduct L D compositeMap :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem map_wittTorusProduct {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (ξ : WittVector p K) :
    Units.map (liftEndo Φ).toMonoidHom (wittTorusProduct L D ξ) = wittTorusProduct (fun z => (L z).map h) D ξ := by
  rw [wittTorusProduct, wittTorusProduct, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_conjugatedTorusPair L D h _ _)
theorem exists_wittTorusProduct_expansions (hL : ∀ z, (L z).down2 = (L 0).down2) : ∃ co compat10 : (Fin n →₀ ℕ) → Compatibility M,
    weightedCoeffBound (L 0) D (fun ξ => (wittTorusProduct L D ξ).1) co ∧ weightedCoeffBound (L 0) D (fun ξ =>
        (wittTorusProduct L D ξ)⁻¹.1) compat10 ∧
    (∀ φ, (∀ z, (L z).commutesWithCalc φ) → (∀ ξ, Commute φ (wittTorusProduct L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧
        Commute φ (compat10 I)) ∧
    ∀ T, (∀ z, (L z).IsCellSplit T) →
      (∀ ξ, Stab (wittTorusProduct L D ξ).1 T ∧ Stab (wittTorusProduct L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (compat10 I) T := by
  obtain ⟨G, π, tensorEval⟩ := exists_graded_torus_pair_expansions L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := GradedPowerSeries.exists_expansion_list_prod (G := G) (A := gradingInvariantSubalgebra L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (tensorEval _ j).1
  obtain ⟨c', hc'⟩ := GradedPowerSeries.exists_expansion_list_prod (G := G) (A := gradingInvariantSubalgebra L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (tensorEval _ j).2
  have val : ∀ ξ, (wittTorusProduct L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [wittTorusProduct, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (wittTorusProduct L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [wittTorusProduct, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, weightedCoeffBound_of_expansion D π hc val, weightedCoeffBound_of_expansion D π hc' val',
      fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end AuxiliaryTheory.CoordinateModels
