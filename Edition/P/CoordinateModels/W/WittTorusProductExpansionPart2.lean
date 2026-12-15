/- Reading edition
Defines torus conjugate pairs and their ordered product over Witt vector coefficients,
proving the product depends only on the first n coefficients and has graded power-series
expansions that commute with compatible operators.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittCoefficientBoundsPart2
import P.CoordinateModels.G.GradedPowerSeriesExpansionsPart2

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
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * torusReflectionPair L D w * (L 0).tor p D (Units.mk0 τ h)
def wittTorusProduct (ξ : WittVector p K) : (Compatibility M)ˣ :=
  (List.ofFn fun j : Fin n =>
    conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem conjugatedTorusPair_zero (w : ZMod (p ^ n)) : conjugatedTorusPair L D w 0 = 1 := by simp [conjugatedTorusPair]

theorem map_conjugatedTorusPair {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (liftEndo Φ).toMonoidHom (conjugatedTorusPair L D w τ) = conjugatedTorusPair (fun z => (L z).map h) D w τ := by
  simp only [conjugatedTorusPair, torusReflectionPair]
  split_ifs <;> simp only [map_mul, map_inv, map_one, GradingRep.map_tor _ h]

private def gradingInvariantSubalgebra : Subalgebra K (Compatibility M) where
  carrier := {x | (∀ φ, (∀ z, (L z).commutesWithCalc φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).IsCellSplit T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one2 T).smul a⟩

private theorem diagonal_mem_invariantSubalgebra (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).subst_computed_inputs f ∈ gradingInvariantSubalgebra L :=
  ⟨fun φ h => (h z f).symm, fun T h => GradingRep.stab_diagonal (h z) f⟩

private theorem mem_of_graded_blocks_mem {G : IntegerGrading M} (hπ : ∀ a, G.π a ∈ gradingInvariantSubalgebra L) (x : Compatibility M)
    (h : ∀ a b, G.π a * x * G.π b ∈ gradingInvariantSubalgebra L) : x ∈ gradingInvariantSubalgebra L := by
  refine ⟨fun φ hφ => GradedSystem.ext_blocks G fun a b => ?_,
    fun T hT => G.stab_of_stab_blocks fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem exists_graded_torus_pair_expansions (hL : ∀ z, (L z).down2 = (L 0).down2) :
    ∃ G : IntegerGrading M, (∀ i, G.π i = (L 0).prob p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, DiagonalBlocks2.HasGradedExpansion G (gradingInvariantSubalgebra L) (fun τ => (conjugatedTorusPair L D w (τ j)).1) c) ∧
      ∃ c, DiagonalBlocks2.HasGradedExpansion G (gradingInvariantSubalgebra L) (fun τ => (conjugatedTorusPair L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, hGSubst, -, hlt⟩ := (L 0).exists_grading_of_opposite (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ gradingInvariantSubalgebra L := hπ a ▸ diagonal_mem_invariantSubalgebra L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.subst_computed_inputs fun i => (t : K) ^ i := (hGSubst _).symm
  have hUnitFamily (v : (Compatibility M)ˣ) (g : K → (Compatibility M)ˣ) (hStepAux5 : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (hWitness : v.1 ∈ gradingInvariantSubalgebra L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, DiagonalBlocks2.HasGradedExpansion G (gradingInvariantSubalgebra L) (fun τ => (g (τ j)).1) c :=
    DiagonalBlocks2.exists_expansion_of_scaled_blocks (f := fun t => (g t).1) (mem_of_graded_blocks_mem L hA) hA hWitness up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [hStepAux5, Units.val_one]
        exact DiagonalBlocks2.one_block_eq_zero_pow_smul up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using DiagonalBlocks2.conjugated_block_eq_pow_smul up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, hGPrimeSubst, -, hlt'⟩ := (L (w * 2⁻¹)).exists_grading_of_opposite (Fact.out : p.Prime).ne_zero D
  have hh i : G'.positive_part_diff_le_log_diff i = G.positive_part_diff_le_log_diff i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have hSSqOne a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (torusReflectionPair L D w).1 = G'.subst_computed_inputs s * G.subst_computed_inputs s := by rw [torusReflectionPair, Units.val_mul, tor, GradingRep.tor_val, hGPrimeSubst]; rfl
  have e' : (torusReflectionPair L D w)⁻¹.1 = G.subst_computed_inputs s * G'.subst_computed_inputs s := by
    rw [torusReflectionPair, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, GradingRep.tor_val, hGPrimeSubst]
    rfl
  have m1 : G.subst_computed_inputs s ∈ gradingInvariantSubalgebra L := hGSubst s ▸ diagonal_mem_invariantSubalgebra L 0 _
  have hSubstMem : G'.subst_computed_inputs s ∈ gradingInvariantSubalgebra L := hGPrimeSubst s ▸ diagonal_mem_invariantSubalgebra L _ _
  have hSandwichEq a b : G.π a * (G'.subst_computed_inputs s * G.subst_computed_inputs s) * G.π b = s b • (G.π a * G'.subst_computed_inputs s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.subst_computed_inputs s), G.diagonal_mul_proj, mul_smul_comm]
  have jacobian_sum_elim_split a b : G.π a * (G.subst_computed_inputs s * G'.subst_computed_inputs s) * G.π b = s a • (G.π a * G'.subst_computed_inputs s * G.π b) := by
    rw [← mul_assoc, G.proj_mul_diagonal, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.subst_computed_inputs s * G.π a) = G.π a := by
    rw [DiagonalBlocks2.diagonal_block_eq_smul_proj hh, smul_smul, hSSqOne, one_smul]
  exact ⟨hUnitFamily _ _ (conjugatedTorusPair_zero L D w) (fun t ht => by simp [conjugatedTorusPair, ht]) (e ▸ mul_mem hSubstMem m1)
      (fun a b hab => by rw [e, hSandwichEq, DiagonalBlocks2.diagonal_block_eq_zero_of_lt hh s hab, _root_.smul_zero])
      (fun a => by rw [e, hSandwichEq, d]) j,
    hUnitFamily _ (fun t => (conjugatedTorusPair L D w t)⁻¹) (by simp [conjugatedTorusPair_zero]) (fun t ht => by simp [conjugatedTorusPair, ht, mul_assoc])
      (e' ▸ mul_mem m1 hSubstMem)
      (fun a b hab => by rw [e', jacobian_sum_elim_split, DiagonalBlocks2.diagonal_block_eq_zero_of_lt hh s hab, _root_.smul_zero])
      (fun a => by rw [e', jacobian_sum_elim_split, d]) j⟩

omit [Fact p.Prime] in
private theorem witt_expansion_of_power_series {N : GradingRep M} {G : IntegerGrading M} (π : ∀ i, G.π i = N.prob p D i)
    {A : Subalgebra K (Compatibility M)}
    {F : (Fin n → K) → Compatibility M} {c : MvPowerSeries (Fin n) (Compatibility M)} (h : DiagonalBlocks2.HasGradedExpansion G A F c)
    {f : WittVector p K → Compatibility M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    weightedCoeffBound N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, DiagonalBlocks2.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, wittMonomial]⟩

theorem wittTorusProduct_zero : wittTorusProduct L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), conjugatedTorusPair_zero]
set_option linter.unusedSectionVars false in
theorem wittTorusProduct_eq_of_coeff_eq {ξ compositeMap : WittVector p K} (h : ∀ j < n, ξ.coeff j = compositeMap.coeff j) :
    wittTorusProduct L D ξ = wittTorusProduct L D compositeMap := by
  simp only [wittTorusProduct, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem map_wittTorusProduct {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ) (ξ : WittVector p K) :
    Units.map (liftEndo Φ).toMonoidHom (wittTorusProduct L D ξ) = wittTorusProduct (fun z => (L z).map h) D ξ := by
  simp only [wittTorusProduct, map_list_prod, List.map_ofFn, Function.comp_def, map_conjugatedTorusPair L D h]
theorem exists_wittTorusProduct_expansions (hL : ∀ z, (L z).down2 = (L 0).down2) : ∃ co compat10 : (Fin n →₀ ℕ) → Compatibility M,
    weightedCoeffBound (L 0) D (fun ξ => (wittTorusProduct L D ξ).1) co ∧ weightedCoeffBound (L 0) D (fun ξ => (wittTorusProduct L D ξ)⁻¹.1) compat10 ∧
    (∀ φ, (∀ z, (L z).commutesWithCalc φ) →
      (∀ ξ, Commute φ (wittTorusProduct L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (compat10 I)) ∧
    ∀ T, (∀ z, (L z).IsCellSplit T) →
      (∀ ξ, Stab (wittTorusProduct L D ξ).1 T ∧ Stab (wittTorusProduct L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (compat10 I) T := by
  obtain ⟨G, hπ, hGSpec⟩ := exists_graded_torus_pair_expansions L D hL
  have val (l : List (Compatibility M)ˣ) : (l.prod : Compatibility M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, DiagonalBlocks2.HasGradedExpansion G (gradingInvariantSubalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert DiagonalBlocks2.exists_expansion_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (hGSpec _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, DiagonalBlocks2.HasGradedExpansion G (gradingInvariantSubalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert DiagonalBlocks2.exists_expansion_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (conjugatedTorusPair L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (hGSpec _ j).2
  exact ⟨_, _, witt_expansion_of_power_series D hπ hc fun _ => rfl, witt_expansion_of_power_series D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end AuxiliaryTheory.CoordinateModels
