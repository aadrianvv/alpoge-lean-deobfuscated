import RationalAbc.LocalEstimate.RelativeStable

/-!
# Blocks and weights of an operator polynomial

The coefficient of a product is a convolution. Insert the identity as
a sum of grid projections into every summand. An intermediate grid
index then lets us add inequalities for the two factors. This works in
an ordered abelian group, so the same argument will later apply to
both a weight and its negative.

Reading of Alpöge–Anonymous–Claude, project 11, P.M10111.
The proof from Integration.GridBlocks uses the standalone geometry records here.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates

open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel
open LinearSystems.Coordinates.GaussianGrid renaming GridProjections → Grading, coordinatesOverSlots → slotIndices
open LinearSystems.Coordinates.GaussianGrid.GridProjections renaming projectGrid → project, gridSpace → gridRange
open LinearSystems.Coordinates.WittCoordinates (Coordinate indicatorWeight)
open LinearSystems.Coordinates.WittCoordinates renaming WittMultiIndex → Exponent, dualIndexWeight → dualWeight
open PrimeGeometry.Estimates renaming GradedWittAction → Grid

-- Use the additive group of the operator ring for subtraction in the convolution algebra.
attribute [local instance 2000] AddGroup.toSubNegMonoid AddCommGroup.toAddGroup
  NonUnitalNonAssocRing.toAddCommGroup
set_option maxHeartbeats 1200000

namespace Projection
-- Project 11 · P.M10111 · lines 10–66
-- Use the grid to recover an operator from all its blocks.
section Grading
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {κ : Type} (G : Grading M κ)

theorem project_empty : project G ∅ = 0 := by simp [project]

open Classical in
theorem project_mul_atom (s : Set κ) (t : κ) :
    project G s * G.π t = if t ∈ s then G.π t else 0 := by
  rw [← G.projectGrid_singleton t, G.projectGrid_mul]
  split_ifs with h
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]
  · rw [Set.inter_singleton_eq_empty.2 h, project_empty]

open Classical in
theorem atom_mul_atom (t' t : κ) : G.π t' * G.π t = if t' = t then G.π t else 0 := by
  split_ifs with h
  · rw [h, G.idem]
  -- This field states the orthogonality of distinct grid projections.
  · exact G.orthogonal _ _ h

theorem sum_atoms : ∑ u ∈ G.π.support, G.π u = 1 := G.total

theorem project_finset (s : Finset κ) : project G ↑s = ∑ u ∈ s, G.π u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [project_empty]
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, G.projectGrid_union (by simpa using ha), G.projectGrid_singleton, ih,
      Finset.sum_insert ha]

theorem block_mul (x y : M.toSubmoduleModel.endomorphismAlgebra) (t t'' : κ) : G.π t'' * (x * y) * G.π t =
    ∑ u ∈ G.π.support, G.π t'' * x * G.π u * (G.π u * y * G.π t) := by
  calc G.π t'' * (x * y) * G.π t = G.π t'' * (x * (∑ u ∈ G.π.support, G.π u) * y) * G.π t := by
        rw [sum_atoms, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc G.π t'' * (x * G.π u * y) * G.π t = G.π t'' * x * (G.π u * G.π u) * y * G.π t := by
              rw [G.idem]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]

theorem column_zero_of_blocks {x : M.toSubmoduleModel.endomorphismAlgebra} {t : κ} (h : ∀ t', G.π t' * x * G.π t = 0) :
    x * G.π t = 0 := by
  calc x * G.π t = (∑ u ∈ G.π.support, G.π u) * x * G.π t := by rw [sum_atoms, one_mul]
    _ = 0 := by rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_eq_zero fun u _ => h u

theorem zero_of_blocks {x : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ t t', G.π t' * x * G.π t = 0) :
    x = 0 := by
  calc x = x * ∑ u ∈ G.π.support, G.π u := by rw [sum_atoms, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun u _ => column_zero_of_blocks G (h u)

theorem mem_range_iff_fixed {s : Set κ} {x : Unit → M.toSubmoduleModel.W} :
    x ∈ (gridRange G s).1 ↔ ∀ i, (project G s).1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  have e := congrArg (fun f : M.toSubmoduleModel.endomorphismAlgebra => f.1 (y i)) (G.projectGrid_mul s s)
  simpa [Set.inter_self] using e

-- Project 11 · P.M10111 · lines 68–102
-- A shift can pass through a projection if we take the inverse image of the set.
def ShiftsBy [Add κ] (f : M.toSubmoduleModel.endomorphismAlgebra) (δ : κ) : Prop := ∀ t, f * G.π t = G.π (t + δ) * f

theorem project_mul_shift [Add κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ShiftsBy G f δ)
    (s : Set κ) : project G s * f = f * project G {t | t + δ ∈ s} := by
  classical
  calc project G s * f = ∑ u ∈ G.π.support, project G s * (f * G.π u) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_atoms, mul_one]
    _ = ∑ u ∈ G.π.support, f * (if u + δ ∈ s then G.π u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hf u, ← mul_assoc, project_mul_atom]
        split_ifs
        · exact (hf u).symm
        · simp
    _ = f * project G {t | t + δ ∈ s} := by
        rw [← Finset.mul_sum]; simp [project, Finsupp.sum]

theorem commute_of_invariant [Add κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ShiftsBy G f δ)
    {s : Set κ} (hs : ∀ t, t + δ ∈ s ↔ t ∈ s) : Commute f (project G s) := by
  rw [Commute, SemiconjBy, project_mul_shift G hf, show {t | t + δ ∈ s} = s from Set.ext hs]

theorem ShiftsBy.mul [AddSemigroup κ] {f g : M.toSubmoduleModel.endomorphismAlgebra} {δ δ' : κ} (hf : ShiftsBy G f δ)
    (hg : ShiftsBy G g δ') : ShiftsBy G (f * g) (δ' + δ) := fun t => by
  rw [mul_assoc, hg t, ← mul_assoc, hf, mul_assoc, add_assoc]

theorem ShiftsBy.pow [AddMonoid κ] {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : κ} (hf : ShiftsBy G f δ) (n : ℕ) :
    ShiftsBy G (f ^ n) (n • δ) := by
  induction n with
  | zero => intro t; simp
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul G hf

theorem mem_bottom_iff_zero {x : Unit → M.toSubmoduleModel.W} : x ∈ (⊥ : M.Sub Unit).1 ↔ x = 0 := by
  rw [Sub.val_bot2, Submodule.mem_bot]

theorem mul_apply (f g : M.toSubmoduleModel.endomorphismAlgebra) (w : M.toSubmoduleModel.W) : (f * g).1 w = f.1 (g.1 w) := rfl
end Grading

-- Project 11 · P.M10111 · lines 104–155
-- A nonzero block pays for the change in weight from its input to its output.
section WeightBound
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {ι : Type} {dep : ι → ℕ} (G : Grading M (Coordinate dep → ℕ))
  {V : Type} [AddCommGroup V] [PartialOrder V] (wt : Coordinate dep → V)

def WeightBound (c c' : (Coordinate dep → ℕ) → V) (F : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (Exponent dep))
    (w : V) : Prop :=
  ∀ a t t', G.π t' * F.coeff a * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt a + c' t'

variable {G wt} {c c' c'' : (Coordinate dep → ℕ) → V} {F F' : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (Exponent dep)}
  {w w' : V}

theorem WeightBound.mono [IsOrderedAddMonoid V] (h : WeightBound G wt c c' F w) (hw : w' ≤ w) :
    WeightBound G wt c c' F w' :=
  fun a t t' hne => (add_le_add_right hw _).trans (h a t t' hne)

theorem weightBound_zero : WeightBound G wt c c' 0 w := fun a t t' hne => by simp at hne

theorem WeightBound.add (h : WeightBound G wt c c' F w) (h' : WeightBound G wt c c' F' w) :
    WeightBound G wt c c' (F + F') w := by
  intro a t t' hne
  by_contra hlt
  apply hne
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), add_zero]

theorem WeightBound.sub (h : WeightBound G wt c c' F w) (h' : WeightBound G wt c c' F' w) :
    WeightBound G wt c c' (F - F') w := by
  intro a t t' hne
  by_contra hlt
  apply hne
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, mul_sub, sub_mul,
    not_ne_iff.1 (mt (h a t t') hlt), not_ne_iff.1 (mt (h' a t t') hlt), sub_zero]

theorem weightBound_sum {κ : Type} (s : Finset κ)
    {F : κ → AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (Exponent dep)} (h : ∀ k ∈ s, WeightBound G wt c c' (F k) w) :
    WeightBound G wt c c' (∑ k ∈ s, F k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weightBound_zero : WeightBound G wt c c' 0 w)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem weightBound_single {m : Exponent dep} {f : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ t t', G.π t' * f * G.π t ≠ 0 → c t + w ≤ Finsupp.weight wt m + c' t') :
    WeightBound G wt c c' (AddMonoidAlgebra.single m f) w := by
  classical
  intro a t t' hne
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with ha
  · subst ha; exact h t t' hne
  · simp at hne

-- Project 11 · P.M10111 · lines 157–207 · adapted
-- The intermediate grid weight cancels. Distribute explicitly in the power difference.
theorem WeightBound.mul [IsOrderedAddMonoid V] (h' : WeightBound G wt c' c'' F' w')
    (h : WeightBound G wt c c' F w) : WeightBound G wt c c'' (F' * F) (w + w') := by
  classical
  intro a t t'' hne
  by_contra hlt
  apply hne
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
  split_ifs with ha
  · rw [block_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_contra hu
    have h₁ := h' a₁ u t'' (left_ne_zero_of_mul hu)
    have h₂ := h a₂ t u (right_ne_zero_of_mul hu)
    apply hlt
    rw [← ha, map_add]
    calc c t + (w + w') = c t + w + w' := (add_assoc _ _ _).symm
      _ ≤ Finsupp.weight wt a₂ + c' u + w' := by gcongr
      _ = Finsupp.weight wt a₂ + (c' u + w') := add_assoc _ _ _
      _ ≤ Finsupp.weight wt a₂ + (Finsupp.weight wt a₁ + c'' t'') := by gcongr
      _ = Finsupp.weight wt a₁ + Finsupp.weight wt a₂ + c'' t'' := by abel
  · simp

theorem weightBound_one (hc : ∀ t, c t ≤ c' t) : WeightBound G wt c c' 1 0 := by
  rw [AddMonoidAlgebra.one_def]
  refine weightBound_single fun t t' hne => ?_
  rw [mul_one, atom_mul_atom] at hne
  split_ifs at hne with ht
  · subst ht; simpa using hc t'
  · exact absurd rfl hne

theorem WeightBound.pow [IsOrderedAddMonoid V] (h : WeightBound G wt c c F w) (n : ℕ) :
    WeightBound G wt c c (F ^ n) (n • w) := by
  induction n with
  | zero => simpa using (weightBound_one fun _ => le_rfl : WeightBound G wt c c 1 0)
  | succ n ih => rw [pow_succ, succ_nsmul']; exact ih.mul h

theorem WeightBound.pow_sub_pow [IsOrderedAddMonoid V]
    {A B : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (Exponent dep)} {x : V} (hA : WeightBound G wt c c A x)
    (hB : WeightBound G wt c c B x) (hAB : WeightBound G wt c c (A - B) (x + x)) (v : ℕ) :
    WeightBound G wt c c (A ^ v - B ^ v) ((v + 1) • x) := by
  induction v with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact weightBound_zero
  | succ v ih =>
    have e : A ^ (v + 1) - B ^ (v + 1) = A * (A ^ v - B ^ v) + (A - B) * B ^ v := by
      rw [pow_succ', pow_succ']; rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [e]
    refine ((hA.mul ih).mono (le_of_eq ?_)).add (((hAB.mul (hB.pow v))).mono (le_of_eq ?_))
    · rw [succ_nsmul _ (v + 1)]
    · simp only [add_smul, one_smul, add_assoc]

-- Project 11 · P.M10111 · lines 209–241
-- Check the building blocks of the polynomial one at a time.
theorem weightBound_shift {f : M.toSubmoduleModel.endomorphismAlgebra} {δ : Coordinate dep → ℕ} (hf : ShiftsBy G f δ)
    (h : ∀ t, c t + w ≤ c' (t + δ)) : WeightBound G wt c c' (AddMonoidAlgebra.single 0 f) w := by
  refine weightBound_single fun t t' hne => ?_
  rw [mul_assoc, hf t, ← mul_assoc, atom_mul_atom] at hne
  split_ifs at hne with ht
  · subst ht; simpa using h t
  · simp at hne

theorem weightBound_projection {s : Set (Coordinate dep → ℕ)} (h : ∀ t ∈ s, c t + w ≤ c' t) :
    WeightBound G wt c c' (AddMonoidAlgebra.single 0 (project G s)) w := by
  refine weightBound_single fun t t' hne => ?_
  rw [mul_assoc, project_mul_atom] at hne
  split_ifs at hne with hs
  · rw [atom_mul_atom] at hne
    split_ifs at hne with ht
    · subst ht; simpa using h _ hs
    · simp at hne
  · simp at hne

theorem weightBound_variable [IsOrderedAddMonoid V] (β : Coordinate dep) :
    WeightBound G wt c c (AddMonoidAlgebra.single (Finsupp.single β 1) 1) (wt β) := by
  refine weightBound_single fun t t' hne => ?_
  rw [mul_one, atom_mul_atom] at hne
  split_ifs at hne with ht
  · subst ht
    rw [Finsupp.weight_single, one_smul, add_comm]
  · simp at hne

theorem weightBound_of_nonneg [IsOrderedAddMonoid V] (hw : ∀ a : Exponent dep, 0 ≤ Finsupp.weight wt a)
    (hc : ∀ t, 0 ≤ c' t) (F : AddMonoidAlgebra M.toSubmoduleModel.endomorphismAlgebra (Exponent dep)) :
    WeightBound G wt (fun _ => 0) c' F 0 :=
  fun a _ t' _ => by simpa using add_nonneg (hw a) (hc t')
end WeightBound

-- Project 11 · P.M10111 · lines 243–271
-- Only coordinates outside the processed set contribute to the remaining weight.
section Weight
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {V : Type} [AddCommGroup V] (wt : Coordinate dep → V)

def remainingWeight (S : Finset (Coordinate dep)) (t : Coordinate dep → ℕ) : V := ∑ β ∈ Sᶜ, t β • wt β

theorem remainingWeight_univ (t : Coordinate dep → ℕ) : remainingWeight wt Finset.univ t = 0 := by
  simp [remainingWeight]

theorem remainingWeight_add_processed {S : Finset (Coordinate dep)} {β : Coordinate dep} (hβ : β ∈ S) (n : ℕ)
    (t : Coordinate dep → ℕ) : remainingWeight wt S (t + Pi.single β n) = remainingWeight wt S t := by
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have : γ ≠ β := fun e => (Finset.mem_compl.1 hγ) (e ▸ hβ)
  simp [this]

theorem remainingWeight_insert {S : Finset (Coordinate dep)} {β : Coordinate dep} (hβ : β ∉ S)
    (t : Coordinate dep → ℕ) : remainingWeight wt (insert β S) t = remainingWeight wt S t - t β • wt β := by
  rw [remainingWeight, remainingWeight, Finset.compl_insert, Finset.sum_erase_eq_sub (Finset.mem_compl.2 hβ)]

theorem remainingWeight_add_unprocessed {S : Finset (Coordinate dep)} (s : Exponent dep)
    (hs : ∀ γ ∈ s.support, γ ∉ S) (t : Coordinate dep → ℕ) :
    remainingWeight wt S (t + s) = remainingWeight wt S t + Finsupp.weight wt s := by
  rw [Finsupp.weight_eq_sum, remainingWeight, remainingWeight]
  rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun γ _ hγ => ?_]
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => by simp [add_smul]
  · have : γ ∉ s.support := fun h => hs γ h (by simpa using hγ)
    simp [Finsupp.notMem_support_iff.1 this]
end Weight

end Projection

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
