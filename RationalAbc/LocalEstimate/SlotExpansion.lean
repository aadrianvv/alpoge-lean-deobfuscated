import RationalAbc.LocalEstimate.SlotSeries
import RationalAbc.LocalEstimate.SlotMotion

/-!
# Polynomial expansion for a product of Witt digit actions

Project 11, P.M71116. The digit actions and their transport are in
SlotTransport. We prove HasSlotExpansions from the integer resolutions
and stability supplied in P.M39365. These spectral inputs remain
assumptions here. Compatibility between two spaces is required for
transport, and plays no role in the expansion in one space.

When the opposite pairs have a common negative half, their integer
resolutions have the same lower spaces. The change between their
diagonals is triangular. Multiplying the two sign operators cancels
the diagonal signs. Conjugation by the torus then multiplies a block
from b to a by the scalar parameter to the power b − a. This gives
one power series per digit. The inverse uses the reverse product.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

theorem Stabilizes.add {φ ψ : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit}
    (h : Stabilizes φ S) (h' : Stabilizes ψ S) : Stabilizes (φ + ψ) S :=
  (Sub.mapEnd_add_le φ ψ S).trans (sup_le h h')

theorem Stabilizes.smul {φ : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit}
    (h : Stabilizes φ S) (c : K) : Stabilizes (c • φ) S :=
  (Sub.mapEnd_smul_le c φ S).trans h

/-- P.M39365:280 and :332–334. The upper space identity is not used. -/
structure ResolutionLaws (C : SlotCalculus M) : Prop where
  stable : ∀ {x : OppositePair M} {S : M.Sub Unit}, cancelsAt x S → ∀ f, Stabilizes (C.eval x f) S
  resolve : ∀ (x : OppositePair M) {p : ℕ}, p ≠ 0 → ∀ D : ℕ, ∃ G : IntegerResolution M,
    (∀ i, G.π i = C.cut x p D i) ∧
    (∀ φ : ℤ → K, G.diagonal φ = C.eval x fun a => φ ⌊a * (p : ℝ) ^ D⌋) ∧
    ∀ i : ℤ, G.below i = ⨆ b > -(i / (p : ℝ) ^ D), x.down.step b

theorem CharacterLaws.torus_val {C : SlotCalculus M} (T : CharacterLaws C)
    (x : OppositePair M) (p D : ℕ) (t : Kˣ) :
    (T.torus x p D t).1 = C.eval x (fun a => (t : K) ^ ⌊a * (p : ℝ) ^ D⌋) := rfl

variable {C : SlotCalculus M} (char : CharacterLaws C) (R : ResolutionLaws C)
variable {p n : ℕ} (L : ZMod (p ^ n) → OppositePair M) (D : ℕ)

-- The coefficients must respect cancellation and commute with every
-- operator that commutes with the spectral family.
private def slotAlgebra (C : SlotCalculus M) : Subalgebra K (M.toSubmoduleModel.endomorphismAlgebra) where
  carrier := {x | (∀ φ, (∀ z, C.commutesWith (L z) φ) → Commute φ x) ∧ ∀ T, (∀ z, cancelsAt (L z) T) → Stabilizes x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stabilizes.one T).smul a⟩

include R in
private theorem eval_mem_slotAlgebra (z : ZMod (p ^ n)) (f : ℝ → K) : C.eval (L z) f ∈ slotAlgebra L C :=
  ⟨fun _ h => (h z f).symm, fun _ h => R.stable (h z) f⟩

private theorem mem_of_blocks {G : IntegerResolution M} (hπ : ∀ a, G.π a ∈ slotAlgebra L C) (x : M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ a b, G.π a * x * G.π b ∈ slotAlgebra L C) : x ∈ slotAlgebra L C := by
  refine ⟨fun φ hφ => IntegerResolution.ext_blocks G fun a b => ?_, fun T hT => G.stable_of_blocks fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

-- The two signs square to one, so both diagonal blocks are the identity.
include R in
private theorem digit_expansions (hL : ∀ z, (L z).down = (L 0).down) : ∃ G : IntegerResolution M, (∀ i, G.π i = C.cut (L 0) p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, SlotSeries.Expansion G (slotAlgebra L C) (fun τ => (char.digitAction L D w (τ j)).1) c) ∧
      ∃ c, SlotSeries.Expansion G (slotAlgebra L C) (fun τ => (char.digitAction L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, lt⟩ := R.resolve (L 0) hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, diag', lower'⟩ := R.resolve (L (w * 2⁻¹)) hp D
  have sameBelow : ∀ i, G'.below i = G.below i := fun i => by rw [lt, lower', hL]
  have hπ : ∀ a, G.π a ∈ slotAlgebra L C := fun a => π a ▸ eval_mem_slotAlgebra R L 0 _
  have tor : ∀ t : Kˣ, (char.torus (L 0) p D t).1 = G.diagonal fun i => (t : K) ^ i := fun t => (fn _).symm
  have hDigit : ∀ (u : (M.toSubmoduleModel.endomorphismAlgebra)ˣ) (f : K → (M.toSubmoduleModel.endomorphismAlgebra)ˣ), u.1 ∈ slotAlgebra L C → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = (char.torus (L 0) p D (Units.mk0 t h))⁻¹ * u * char.torus (L 0) p D (Units.mk0 t h)) →
      ∃ c, SlotSeries.Expansion G (slotAlgebra L C) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine SlotSeries.expansion_of_scaled_blocks (f := fun t => (f t).1) (mem_of_blocks L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact SlotSeries.zero_block up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact SlotSeries.conjugate_block up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have sign_sq : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have sign₀ : (char.torus (L 0) p D (-1)).1 = G.diagonal s := by simp only [tor, s]
  have sign₁ : (char.torus (L (w * 2⁻¹)) p D (-1)).1 = G'.diagonal s := by
    simp only [CharacterLaws.torus_val, diag', s]
  have val : (char.signProduct L D w).1 = G'.diagonal s * G.diagonal s := by rw [CharacterLaws.signProduct, Units.val_mul, sign₀, sign₁]
  have val' : (char.signProduct L D w)⁻¹.1 = G.diagonal s * G'.diagonal s := by
    rw [CharacterLaws.signProduct, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, sign₀, sign₁]
  have mem₀ : G.diagonal s ∈ slotAlgebra L C := fn s ▸ eval_mem_slotAlgebra R L 0 _
  have mem₁ : G'.diagonal s ∈ slotAlgebra L C := diag' s ▸ eval_mem_slotAlgebra R L _ _
  have block : ∀ a b, G.π a * (char.signProduct L D w).1 * G.π b = s b • (G.π a * G'.diagonal s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.diagonal s), G.diagonal_mul, mul_smul_comm]
  have invBlock : ∀ a b, G.π a * (char.signProduct L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.diagonal s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.mul_diagonal, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine hDigit (char.signProduct L D w) (char.digitAction L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (char.digit_zero L D w)
      fun t ht => dite_eq_right ht
    · rw [block, SlotSeries.diagonal_triangular sameBelow s h, _root_.smul_zero]
    · rw [block, SlotSeries.diagonal_same_block sameBelow, smul_smul, sign_sq, one_smul]
  · refine hDigit (char.signProduct L D w)⁻¹ (fun t => (char.digitAction L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [CharacterLaws.digit_zero, inv_one]) fun t ht => ?_
    · rw [invBlock, SlotSeries.diagonal_triangular sameBelow s h, _root_.smul_zero]
    · rw [invBlock, SlotSeries.diagonal_same_block sameBelow, smul_smul, sign_sq, one_smul]
    · rw [CharacterLaws.digitAction, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem slotPolynomial_of_expansion {N : OppositePair M} {G : IntegerResolution M} (π : ∀ i, G.π i = C.cut N p D i) {A : Subalgebra K (M.toSubmoduleModel.endomorphismAlgebra)}
    {F : (Fin n → K) → M.toSubmoduleModel.endomorphismAlgebra} {c : MvPowerSeries (Fin n) (M.toSubmoduleModel.endomorphismAlgebra)} (h : SlotSeries.Expansion G A F c)
    {f : WittVector p K → M.toSubmoduleModel.endomorphismAlgebra} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    SlotPolynomial M (C.cut N p D) f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, SlotSeries.homogeneousPart, Finset.sum_mul, smul_mul_assoc, slotMonomial] using h.poly _ a k

omit [Fact p.Prime] in
theorem slotAction_eq_of_coeff {ξ η : WittVector p K} (h : ∀ j < n, ξ.coeff j = η.coeff j) : char.slotAction L D ξ = char.slotAction L D η :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
-- Expand the forward list and the reversed list of inverses separately.
include R in
theorem exists_expansion (hL : ∀ z, (L z).down = (L 0).down) : ∃ co invCoeffs : (Fin n →₀ ℕ) → M.toSubmoduleModel.endomorphismAlgebra,
    SlotPolynomial M (C.cut (L 0) p D) (fun ξ => (char.slotAction L D ξ).1) co ∧ SlotPolynomial M (C.cut (L 0) p D) (fun ξ => (char.slotAction L D ξ)⁻¹.1) invCoeffs ∧
    (∀ φ, (∀ z, C.commutesWith (L z) φ) → (∀ ξ, Commute φ (char.slotAction L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (invCoeffs I)) ∧
    ∀ T, (∀ z, cancelsAt (L z) T) →
      (∀ ξ, Stabilizes (char.slotAction L D ξ).1 T ∧ Stabilizes (char.slotAction L D ξ)⁻¹.1 T) ∧ ∀ I, Stabilizes (co I) T ∧ Stabilizes (invCoeffs I) T := by
  obtain ⟨G, π, hDigit⟩ := digit_expansions char R L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (char.digitAction L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (char.digitAction L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := SlotSeries.expansion_prod (G := G) (A := slotAlgebra L C) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (hDigit _ j).1
  obtain ⟨c', hc'⟩ := SlotSeries.expansion_prod (G := G) (A := slotAlgebra L C) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (hDigit _ j).2
  have val : ∀ ξ, (char.slotAction L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [CharacterLaws.slotAction, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (char.slotAction L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [CharacterLaws.slotAction, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, slotPolynomial_of_expansion D π hc val, slotPolynomial_of_expansion D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩
/-- Discharge the expansion hypothesis of SlotTransport.eventual_slot. -/
theorem ResolutionLaws.hasSlotExpansions {p : ℕ} [Fact p.Prime]
    {M : ValuedSpace.{0} (PrimeFieldClosure p)} {C : SlotCalculus M}
    (R : ResolutionLaws C) (char : CharacterLaws C) : SlotTransport.HasSlotExpansions char :=
  fun L D hL => exists_expansion char R L D hL

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
