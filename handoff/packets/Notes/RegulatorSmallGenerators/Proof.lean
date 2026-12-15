module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Project 01 · P.M30313:8–92 (adapted).

Polarization turns the group height into a Gram matrix. An assumed
product bound for independent lattice rows then gives both a regulator
bound and simultaneous generation by small-height points.
-/

set_option autoImplicit false

namespace RegulatorSmallGeneratorsTeaching

open Matrix

variable {T : Type} [AddCommGroup T]

private noncomputable def polarValue (q : T → ℝ) (a b : T) : ℝ :=
  (q (a + b) - q a - q b) / 2

-- project-01 · P.M30313 · lines 8–33 · isolate the midpoint equation before additivity
private theorem polarizationMidpoint (q : T → ℝ)
    (parallelogram : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (a b c : T) :
    polarValue q a (b + c) + polarValue q a (b - c) = 2 * polarValue q a b := by
  have translated := parallelogram (a + b) c
  have centered := parallelogram b c
  simp only [polarValue, ← add_assoc a b c, ← add_sub_assoc a b c]
  linarith

-- project-01 · P.M30313 · lines 8–33 · w799124.w747341 · adapted
/-- Symmetry of the polar expression transports additivity to its other argument. -/
theorem existsBiadditivePolarization (q : T → ℝ)
    (parallelogram : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    ∃ β : T →+ T →+ ℝ, (∀ a b, β a b = (q (a + b) - q a - q b) / 2) ∧ ∀ a, β a a = q a := by
  have zeroHeight : q 0 = 0 := by
    have root := parallelogram 0 0
    simp only [add_zero, sub_zero] at root
    linarith
  have polarAtZero (a : T) : polarValue q a 0 = 0 := by simp [polarValue, zeroHeight]
  have polarOdd (a b : T) : polarValue q a (-b) = -polarValue q a b := by
    have centered := polarizationMidpoint q parallelogram a 0 b
    simp only [zero_add, zero_sub, polarAtZero, mul_zero] at centered
    linarith
  have polarAdd (a b c : T) :
      polarValue q a (b + c) = polarValue q a b + polarValue q a c := by
    have first := polarizationMidpoint q parallelogram a b c
    have second := polarizationMidpoint q parallelogram a c b
    rw [add_comm c b, ← neg_sub b c, polarOdd] at second
    linarith
  have polarSymmetric (a b : T) : polarValue q a b = polarValue q b a := by
    unfold polarValue
    rw [add_comm a b]
    ring
  let right (a : T) : T →+ ℝ := AddMonoidHom.mk' (polarValue q a) (polarAdd a)
  let pairing : T →+ T →+ ℝ := AddMonoidHom.mk' right fun a b => by
    apply AddMonoidHom.ext
    intro c
    change polarValue q (a + b) c = polarValue q a c + polarValue q b c
    rw [polarSymmetric (a + b) c, polarSymmetric a c, polarSymmetric b c]
    exact polarAdd c a b
  refine ⟨pairing, fun _ _ => rfl, fun a => ?_⟩
  have same := parallelogram a a
  rw [sub_self, zeroHeight] at same
  change polarValue q a a = q a
  unfold polarValue
  linarith

-- project-01 · P.M30313 · lines 35–41 · w799124.v489398 · adapted
/-- The Gram quadratic form evaluates the height of the corresponding group element. -/
theorem gramFormEvaluatesHeight (q : T → ℝ)
    (parallelogram : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    {r : ℕ} (P : Fin r → T) (n : Fin r → ℤ) :
    ((fun i => (n i : ℝ)) ⬝ᵥ (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) *ᵥ
      fun i => (n i : ℝ)) = q (∑ i, n i • P i) := by
  obtain ⟨β, entry, diagonal⟩ := existsBiadditivePolarization q parallelogram
  let v : T := ∑ i, n i • P i
  have expand (a : T) : β a v = ∑ j, (n j : ℝ) * β a (P j) := by
    simp only [v, map_sum, map_zsmul, zsmul_eq_mul]
  have expandBoth : β v v = ∑ i, (n i : ℝ) * ∑ j, (n j : ℝ) * β (P i) (P j) := by
    have first : β v = ∑ i, n i • β (P i) := by simp only [v, map_sum, map_zsmul]
    rw [first, AddMonoidHom.finsetSum_apply]
    simp only [AddMonoidHom.zsmul_apply, zsmul_eq_mul, expand]
  calc
    _ = ∑ i, (n i : ℝ) * ∑ j, β (P i) (P j) * (n j : ℝ) := by
      simp only [dotProduct, mulVec, of_apply, entry]
    _ = ∑ i, (n i : ℝ) * ∑ j, (n j : ℝ) * β (P i) (P j) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = β v v := expandBoth.symm
    _ = _ := diagonal v

-- project-01 · P.M30313 · lines 43–48 · w799124.v456095 · adapted
/-- Linear independence rules out torsion for a nonzero integer combination. -/
theorem nonzeroCombinationIsNontorsion {r : ℕ} (P : Fin r → T)
    (independent : LinearIndependent ℤ P) (n : Fin r → ℤ) (nonzero : n ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, n i • P i) := by
  intro torsion
  obtain ⟨k, kNonzero, annihilates⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp torsion
  have scaledSum : (∑ i, (k * n i) • P i) = 0 := by
    simpa only [Finset.smul_sum, smul_smul] using annihilates
  have scaledCoefficients := Fintype.linearIndependent_iff.mp independent _ scaledSum
  exact nonzero (funext fun i => (mul_eq_zero.mp (scaledCoefficients i)).resolve_left kNonzero)

-- project-01 · P.M30313 · lines 63–67 · adjugate identity before the height estimate
private theorem adjugateRecoversGenerators {r : ℕ} (P : Fin r → T)
    (rows : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    rows.det • P i = ∑ j, rows.adjugate i j • ∑ l, rows j l • P l := by
  calc
    _ = ∑ l, (rows.det • (1 : Matrix (Fin r) (Fin r) ℤ)) i l • P l := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ l, (rows.adjugate * rows) i l • P l := by rw [Matrix.adjugate_mul]
    _ = _ := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm

-- project-01 · P.M30313 · lines 50–75 · w799124.fin · adapted
/-- A product bound for nonzero rows controls every row and recovers a common multiple. -/
theorem regulatorAndGeneratorsFromRows (q : T → ℝ) (B r : ℕ) (P : Fin r → T) (d : ℝ)
    (BPositive : 0 < B) (heightGap : ∀ n : Fin r → ℤ, n ≠ 0 → 1 ≤ B * q (∑ i, n i • P i))
    (rows : Matrix (Fin r) (Fin r) ℤ) (independentRows : rows.det ≠ 0)
    (productBound : ∏ j, q (∑ i, rows j i • P i) ≤ r ^ r * d) :
    1 ≤ (B * r) ^ r * d ∧
      ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * d ∧
        ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t} := by
  have positive : (0 : ℝ) < B := by exact_mod_cast BPositive
  let point (j : Fin r) : T := ∑ i, rows j i • P i
  let cost (j : Fin r) : ℝ := B * q (point j)
  let budget : ℝ := (B * r) ^ r * d
  let threshold := budget / B
  have costAtLeastOne (j : Fin r) : 1 ≤ cost j :=
    heightGap (rows j) fun zeroRow =>
      independentRows (det_eq_zero_of_row_eq_zero j (congrFun zeroRow))
  have subproductAtLeastOne (s : Finset (Fin r)) : 1 ≤ ∏ j ∈ s, cost j :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      (fun j _ => costAtLeastOne j)
  have costsFit : ∏ j, cost j ≤ budget := by
    dsimp [cost, budget]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left productBound (by positivity)
  have rowFits (j : Fin r) : q (point j) ≤ threshold := by
    apply (le_div_iff₀' positive).mpr
    change cost j ≤ budget
    calc
      cost j ≤ cost j * ∏ l ∈ Finset.univ.erase j, cost l :=
        le_mul_of_one_le_right (zero_le_one.trans (costAtLeastOne j)) (subproductAtLeastOne _)
      _ = ∏ l, cost l := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
      _ ≤ budget := costsFit
  refine ⟨(subproductAtLeastOne _).trans costsFit, threshold, rows.det.natAbs,
    Int.natAbs_ne_zero.mpr independentRows, (mul_div_cancel₀ _ positive.ne').le, fun i => ?_⟩
  let small : AddSubgroup T := AddSubgroup.closure {a | q a ≤ threshold}
  have rowMem (j : Fin r) : point j ∈ small :=
    AddSubgroup.subset_closure (show point j ∈ {a : T | q a ≤ threshold} from rowFits j)
  have scaledInSpan : rows.det • P i ∈ small := by
    rw [adjugateRecoversGenerators]
    exact sum_mem fun j _ => zsmul_mem (rowMem j) _
  change rows.det.natAbs • P i ∈ small
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
  exact zsmul_mem scaledInSpan _

-- project-01 · P.M62711 · line 88 · v376252
noncomputable def heightPairingDet {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ :=
  (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det

-- project-01 · P.M62711 · lines 144–146 · w883798
def IndependentLatticeVectorBound : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ),
  0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) →
  ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det

-- project-01 · P.M62711 · lines 38,147–149 · w217499 and w672629
def GramDeterminantAndGenerationBounds : Prop :=
  ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T),
    ((∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) → 0 < B →
    (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P →
    1 ≤ (B * r) ^ r * heightPairingDet q P ∧
      ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * heightPairingDet q P ∧
        ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}

-- project-01 · P.M30313 · lines 79–92 · w249175.P.v675756 · adapted
/-- Apply the supplied independent-vector bound to the Gram form and recover the original generators. -/
theorem regulatorSmallGenerators (independentVectorBound : IndependentLatticeVectorBound) :
    GramDeterminantAndGenerationBounds := by
  intro T _ q B r P qLaw positive heightGap independent
  have BRealPositive : (0 : ℝ) < B := by exact_mod_cast positive
  have gapOnCoordinates (n : Fin r → ℤ) (nonzero : n ≠ 0) :
      1 ≤ B * q (∑ i, n i • P i) :=
    heightGap _ (nonzeroCombinationIsNontorsion P independent n nonzero)
  let G : Matrix (Fin r) (Fin r) ℝ := of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2
  have symmetric : G.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [G, of_apply]
    rw [add_comm (P i) (P j)]
    ring
  have evaluates (n : Fin r → ℤ) :
      ((fun i => (n i : ℝ)) ⬝ᵥ G *ᵥ fun i => (n i : ℝ)) = q (∑ i, n i • P i) :=
    gramFormEvaluatesHeight q qLaw.2 P n
  have gapOnGram (n : Fin r → ℤ) (nonzero : n ≠ 0) :
      1 / (B : ℝ) ≤ (fun i => (n i : ℝ)) ⬝ᵥ G *ᵥ fun i => (n i : ℝ) := by
    rw [evaluates]
    exact (div_le_iff₀' BRealPositive).mpr (gapOnCoordinates n nonzero)
  obtain ⟨rows, nonzeroDet, productBound⟩ :=
    independentVectorBound r G (1 / B) (by positivity) symmetric gapOnGram
  simp only [evaluates] at productBound
  exact regulatorAndGeneratorsFromRows q B r P (heightPairingDet q P) positive
    gapOnCoordinates rows nonzeroDet productBound

end RegulatorSmallGeneratorsTeaching
