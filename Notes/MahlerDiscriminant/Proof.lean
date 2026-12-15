module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
Project 05, P.M74247, lines 11–87. Bound the complex discriminant by Mahler
measure. Each erased-root product is weighted by the size of its missing
root, allowing one global cancellation instead of division at each root.
-/

public section

open Polynomial

namespace MahlerDiscriminantTeaching

-- Project 05 · P.M74247 · lines 11–13 · w825482 · adapted
private theorem normOfMappedProduct {ι : Type*} (s : Multiset ι) (φ : ι → ℂ) :
    ‖(s.map φ).prod‖ = (s.map fun i => ‖φ i‖).prod := by
  calc
    ‖(s.map φ).prod‖ = ((s.map φ).map fun z => ‖z‖).prod :=
      map_multiset_prod (normHom : ℂ →*₀ ℝ) (s.map φ)
    _ = _ := by simp only [Multiset.map_map, Function.comp_def]

-- Project 05 · P.M74247 · lines 15–21 · w133483 · adapted
private theorem rootDistanceLeWeightedProduct (α β : ℂ) :
    ‖α - β‖ ≤ 2 * max 1 ‖α‖ * max 1 ‖β‖ := by
  let a := max 1 ‖α‖
  let b := max 1 ‖β‖
  have aLeProduct : a ≤ a * b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 ‖β‖)
      (zero_le_one.trans (le_max_left 1 ‖α‖))
  have bLeProduct : b ≤ a * b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 ‖α‖)
      (zero_le_one.trans (le_max_left 1 ‖β‖))
  change ‖α - β‖ ≤ 2 * a * b
  calc
    ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le α β
    _ ≤ a + b := add_le_add (le_max_right 1 ‖α‖) (le_max_right 1 ‖β‖)
    _ ≤ a * b + a * b := add_le_add aLeProduct bLeProduct
    _ = _ := by ring

-- Project 05 · P.M74247 · lines 23–87 · w035628 · adapted
/-- The discriminant of a positive-degree complex polynomial is bounded by the
product of the root sizes used in its Mahler measure. Repeated roots are
allowed; erasing a root below removes just one occurrence. -/
theorem normDiscriminantLeMahlerPower (f : ℂ[X]) (degreePos : 0 < f.natDegree) :
    ‖f.discr‖ ≤ 2 ^ (f.natDegree * (f.natDegree - 1)) *
      f.mahlerMeasure ^ (2 * (f.natDegree - 1)) := by
  classical
  obtain ⟨k, degree⟩ : ∃ k, f.natDegree = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos degreePos).symm⟩
  have leadingNonzero : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt degreePos)
  have splits : f.Splits := IsAlgClosed.splits f
  have rootCount : f.roots.card = k + 1 := by rw [← degree, splits.natDegree_eq_card_roots]
  set weight : ℂ → ℝ := fun z => max 1 ‖z‖ with weightDef
  have weightAtLeastOne (z : ℂ) : 1 ≤ weight z := le_max_left _ _
  set rootWeightProd := (f.roots.map weight).prod with rootWeightProdDef
  have rootWeightPos : 0 < rootWeightProd := Multiset.prod_pos fun value member => by
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp member
    exact one_pos.trans_le (weightAtLeastOne z)
  let distanceProd (α : ℂ) := ((f.roots.erase α).map fun β => ‖α - β‖).prod
  let allDistances := (f.roots.map distanceProd).prod

  -- The resultant of f and its derivative is a product over all roots.
  have derivativeAtRoot (α : ℂ) (rootMem : α ∈ f.roots) :
      f.derivative.eval α = f.leadingCoeff * ((f.roots.erase α).map (α - ·)).prod := by
    conv_lhs => rw [splits.eq_prod_roots]
    rw [derivative_C_mul, eval_C_mul, eval_multiset_prod_X_sub_C_derivative rootMem]
  have resultantAtRoots := resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (natDegree_derivative_le f) splits
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.1 degreePos),
    Multiset.map_congr rfl derivativeAtRoot, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, rootCount, degree, Nat.add_sub_cancel] at resultantAtRoots
  have discriminantAsProduct :
      ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * k) * allDistances := by
    have normEquation := congrArg norm resultantAtRoots
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, normOfMappedProduct]
      at normEquation
    change ‖f.discr‖ = ‖f.leadingCoeff‖ ^ (2 * k) *
      (f.roots.map fun α => ((f.roots.erase α).map fun β => ‖α - β‖).prod).prod
    refine mul_left_cancel₀ (norm_ne_zero_iff.2 leadingNonzero) (normEquation.trans ?_)
    ring

  -- Restore the erased root's weight in each product. This keeps all
  -- estimates multiplicative, with no division by an individual weight.
  have weightedInner (α : ℂ) (rootMem : α ∈ f.roots) :
      weight α * distanceProd α ≤ (2 : ℝ) ^ k * weight α ^ k * rootWeightProd := by
    have remainingCount : (f.roots.erase α).card = k := by
      rw [Multiset.card_erase_of_mem rootMem, rootCount]
      rfl
    have restoreRootWeight : weight α * ((f.roots.erase α).map weight).prod = rootWeightProd := by
      rw [rootWeightProdDef]
      exact Multiset.prod_map_erase rootMem
    calc
      _ ≤ weight α * ((f.roots.erase α).map fun β => 2 * weight α * weight β).prod :=
        mul_le_mul_of_nonneg_left
          (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
            (fun β _ => rootDistanceLeWeightedProduct α β))
          (zero_le_one.trans (weightAtLeastOne α))
      _ = weight α * ((2 : ℝ) ^ k * weight α ^ k * ((f.roots.erase α).map weight).prod) := by
        rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const',
          Multiset.prod_replicate, Multiset.map_const', Multiset.prod_replicate, remainingCount]
      _ = (2 : ℝ) ^ k * weight α ^ k * (weight α * ((f.roots.erase α).map weight).prod) := by ring
      _ = _ := by rw [restoreRootWeight]
  have distanceNonneg (α : ℂ) : 0 ≤ distanceProd α :=
    Multiset.prod_nonneg fun value member => by
      obtain ⟨β, _, rfl⟩ := Multiset.mem_map.mp member
      exact norm_nonneg _
  have comparedProducts :
      rootWeightProd * allDistances ≤ rootWeightProd * ((2 : ℝ) ^ ((k + 1) * k) *
        rootWeightProd ^ (2 * k)) := by
    calc
      _ = (f.roots.map fun α => weight α * distanceProd α).prod := by
        rw [Multiset.prod_map_mul]
      _ ≤ (f.roots.map fun α => (2 : ℝ) ^ k * weight α ^ k * rootWeightProd).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun α _ => mul_nonneg (zero_le_one.trans (weightAtLeastOne α)) (distanceNonneg α))
          weightedInner
      _ = ((2 : ℝ) ^ k) ^ (k + 1) * rootWeightProd ^ k * rootWeightProd ^ (k + 1) := by
        rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.map_const',
          Multiset.prod_replicate, Multiset.prod_map_pow, Multiset.map_const',
          Multiset.prod_replicate, rootCount, ← rootWeightProdDef]
      _ = (2 : ℝ) ^ ((k + 1) * k) * (rootWeightProd ^ (2 * k) * rootWeightProd) := by
        have totalExponent : k + (k + 1) = 2 * k + 1 := by omega
        rw [← pow_mul, Nat.mul_comm k (k + 1), mul_assoc, ← pow_add, totalExponent, pow_succ]
      _ = _ := by ring

  -- Cancel the full weight product once, then include the leading coefficient.
  have distancesBound :
      allDistances ≤ (2 : ℝ) ^ ((k + 1) * k) * rootWeightProd ^ (2 * k) :=
    le_of_mul_le_mul_left comparedProducts rootWeightPos
  rw [discriminantAsProduct, mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← weightDef,
    ← rootWeightProdDef, degree, Nat.add_sub_cancel, mul_pow]
  calc
    _ ≤ ‖f.leadingCoeff‖ ^ (2 * k) * ((2 : ℝ) ^ ((k + 1) * k) * rootWeightProd ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left distancesBound (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

end MahlerDiscriminantTeaching
