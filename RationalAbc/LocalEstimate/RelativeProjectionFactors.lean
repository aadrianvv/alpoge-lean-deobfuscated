import RationalAbc.LocalEstimate.RelativeGridBlocks

/-!
# Build the polynomial whose coefficients are the projections

Process the coordinates in increasing level. On the slice t(β) = v,
the factor for β advances the step operator to its cutoff and records
v in a formal variable, corrected by the higher-level remainder.
The rightmost factor acts first. The order matters because a correction
may change a later slice.

Reading of Alpöge–Anonymous–Claude, project 11, P.M34782.
The proof from Integration.ProjectionFactors uses the standalone geometry records here.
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
-- Project 11 · P.M34782 · lines 10–40
-- The leading factor drops the correction. Its coefficients will control the diagonal.
section Projections
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : Grid p dep) (h : ℕ)

abbrev OperatorPolynomial : Type := AddMonoidAlgebra Z.N.toSubmoduleModel.endomorphismAlgebra (Exponent dep)

abbrev constantOperator : Z.N.toSubmoduleModel.endomorphismAlgebra →+* OperatorPolynomial Z := AddMonoidAlgebra.singleZeroRingHom

theorem constantOperator_apply (f : Z.N.toSubmoduleModel.endomorphismAlgebra) :
    constantOperator Z f = AddMonoidAlgebra.single 0 f := rfl

def formalVariable (β : Coordinate dep) : OperatorPolynomial Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def correction (β : Coordinate dep) : Z.N.toSubmoduleModel.endomorphismAlgebra := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : Coordinate dep) (v : ℕ) : Z.N.toSubmoduleModel.endomorphismAlgebra := project Z.G {t | t β = v}

def cutoff (p h : ℕ) (β : Coordinate dep) : ℕ := p ^ β.1.2 * h

def factor (β : Coordinate dep) : OperatorPolynomial Z :=
  ∑ v ∈ Finset.range (cutoff p h β + 1), (formalVariable Z β - constantOperator Z (correction Z β)) ^ v *
    constantOperator Z (Z.ν β ^ (cutoff p h β - v) * slice Z β v)

def leadingFactor (β : Coordinate dep) : OperatorPolynomial Z :=
  ∑ v ∈ Finset.range (cutoff p h β + 1), formalVariable Z β ^ v *
    constantOperator Z (Z.ν β ^ (cutoff p h β - v) * slice Z β v)

def orderedProduct (F : Coordinate dep → OperatorPolynomial Z) : List (Coordinate dep) → OperatorPolynomial Z
  | [] => 1
  | β :: l => orderedProduct F l * F β

-- Project 11 · P.M34782 · lines 41–92
-- An earlier slice is unchanged by a correction supported at later levels.
theorem generator_eq_step_add_correction (β : Coordinate dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + correction Z β := by
  rw [Z.generator β, correction, Finsupp.sum]

theorem level_lt_of_correction {β : Coordinate dep} {s : Exponent dep} (hs : s ∈ (Z.r β).support) {γ : Coordinate dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.remainder_support β s hs).1 γ hγ).2

theorem correction_zero_at_lower_level {β j : Coordinate dep} (hj : j.1.2 ≤ β.1.2) {s : Exponent dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (level_lt_of_correction Z hs hjs))

theorem step_power_shifts (β : Coordinate dep) (n : ℕ) : ShiftsBy Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : Coordinate dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using ShiftsBy.pow Z.G (Z.generator_step β) n

theorem step_power_commutes_slice {j k : Coordinate dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  commute_of_invariant Z.G (step_power_shifts Z k n) fun t => by simp [hjk]

theorem term_commutes_slice (k : Coordinate dep) {s : Exponent dep} {j : Coordinate dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  commute_of_invariant Z.G (Z.remainder_step k s) fun t => by simp [hsj]

theorem correction_commutes_slice {k j : Coordinate dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (correction Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => term_commutes_slice Z k (correction_zero_at_lower_level Z hj hs) v

theorem correction_commutes_step_power (k j : Coordinate dep) (n : ℕ) : Commute (correction Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem corrections_commute (k j : Coordinate dep) : Commute (correction Z k) (correction Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem formalVariable_commutes (β : Coordinate dep) (F : OperatorPolynomial Z) : Commute (formalVariable Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem factor_commutes_later_generator {j k : Coordinate dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (factor Z h j) (constantOperator Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [generator_eq_step_add_correction]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (formalVariable_commutes Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using correction_commutes_step_power Z j k 1) (corrections_commute Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (correction_commutes_step_power Z k j _).symm
  · exact Commute.add_right (by simpa using (step_power_commutes_slice Z hjk 1 v).symm)
      (correction_commutes_slice Z hj v).symm

theorem slice_mul_step (β : Coordinate dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * project Z.G {t | t β + 1 = v} := by
  rw [slice, project_mul_shift Z.G (Z.generator_step β)]
  congr 2
  ext t; simp

-- Project 11 · P.M34782 · lines 94–128 · adapted
-- Move the generator through its factor. Use erw to cancel the last slice explicitly.
theorem factor_mul_generator (β : Coordinate dep) :
    factor Z h β * constantOperator Z (Z.ϱ (MvPolynomial.X β)) = formalVariable Z β * factor Z h β -
      (formalVariable Z β - constantOperator Z (correction Z β)) ^ (cutoff p h β + 1) *
        constantOperator Z (slice Z β (cutoff p h β)) := by
  set A := formalVariable Z β - constantOperator Z (correction Z β) with hA
  set T := cutoff p h β
  have hCommute : Commute (constantOperator Z (correction Z β)) (factor Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (formalVariable_commutes Z β _).symm (Commute.refl _)) v
    · exact correction_commutes_step_power Z β β _
    · exact correction_commutes_slice Z le_rfl v
  have hStep : factor Z h β * constantOperator Z (Z.ν β) =
      A * factor Z h β - A ^ (T + 1) * constantOperator Z (slice Z β T) := by
    simp only [factor, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * constantOperator Z (Z.ν β ^ (T - 0) * slice Z β 0) * constantOperator Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, slice_mul_step]
      simp [project_empty]
    have hT : A * (A ^ T * constantOperator Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * constantOperator Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT]
    erw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * constantOperator Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          constantOperator Z (Z.ν β)
        = A ^ (u + 1) * constantOperator Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * constantOperator Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [slice_mul_step, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * constantOperator Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [generator_eq_step_add_correction, map_add, mul_add, hStep, ← hCommute.eq, hA]
  erw [sub_mul, sub_right_comm, sub_add_cancel]

-- Project 11 · P.M34782 · lines 130–176
-- The ordered product is reversed so the first coordinate acts first.
theorem orderedProduct_append (F : Coordinate dep → OperatorPolynomial Z) (l₁ l₂ : List (Coordinate dep)) :
    orderedProduct Z F (l₁ ++ l₂) = orderedProduct Z F l₂ * orderedProduct Z F l₁ := by
  induction l₁ with
  | nil => simp [orderedProduct]
  | cons β l ih => simp [orderedProduct, ih, mul_assoc]

theorem orderedProduct_commutes (F : Coordinate dep → OperatorPolynomial Z) (x : OperatorPolynomial Z) (l : List (Coordinate dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (orderedProduct Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def stepProduct (l : List (Coordinate dep)) (x : Coordinate dep → ℕ) : Z.N.toSubmoduleModel.endomorphismAlgebra :=
  (l.map fun β => Z.ν β ^ x β).prod

def exponentSum (l : List (Coordinate dep)) (x : Coordinate dep → ℕ) : Exponent dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem step_powers_commute (β γ : Coordinate dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem stepProduct_add (l : List (Coordinate dep)) (x y : Coordinate dep → ℕ) :
    stepProduct Z l (x + y) = stepProduct Z l x * stepProduct Z l y := by
  induction l with
  | nil => simp [stepProduct]
  | cons β l ih =>
    simp only [stepProduct, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact step_powers_commute Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem stepProduct_perm {l₁ l₂ : List (Coordinate dep)} (hl : l₁.Perm l₂) (x : Coordinate dep → ℕ) :
    stepProduct Z l₁ x = stepProduct Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    step_powers_commute Z β γ _ _))

theorem stepProduct_shifts (l : List (Coordinate dep)) (x : Coordinate dep → ℕ) :
    ∃ δ, ShiftsBy Z.G (stepProduct Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [stepProduct]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show ShiftsBy Z.G (Z.ν β ^ x β * stepProduct Z l x) _ from
      (step_power_shifts Z β (x β)).mul Z.G hδ⟩

-- Project 11 · P.M34782 · lines 178–232
-- A leading factor picks one slice, giving a single monomial on each grid block.
theorem single_commutes_leadingFactor {β γ : Coordinate dep} (hne : β ≠ γ) (m : Exponent dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (leadingFactor Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((formalVariable_commutes Z γ _).symm).pow_right v
  · rw [constantOperator_apply]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((step_powers_commute Z β γ _ _).mul_right (step_power_commutes_slice Z hne.symm k v))

theorem leadingFactor_mul_atom (β : Coordinate dep) (u : Coordinate dep → ℕ) :
    leadingFactor Z h β * constantOperator Z (Z.G.π u) = if u β ≤ cutoff p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (cutoff p h β - u β)) *
        constantOperator Z (Z.G.π u) else 0 := by
  classical
  have hTerm : ∀ v, formalVariable Z β ^ v * constantOperator Z (Z.ν β ^ (cutoff p h β - v) * slice Z β v) *
      constantOperator Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (cutoff p h β - u β)) * constantOperator Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, project_mul_atom]
    by_cases hSlice : u β = v
    · subst hSlice
      simp only [Set.mem_ofPred_eq, ite_true, formalVariable, AddMonoidAlgebra.single_pow, one_pow,
        constantOperator_apply, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [hSlice]
  rw [leadingFactor, Finset.sum_mul]
  simp only [hTerm]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem leadingProduct_mul_atom (u : Coordinate dep → ℕ) (l : List (Coordinate dep)) (hl : l.Nodup) :
    orderedProduct Z (leadingFactor Z h) l * constantOperator Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ cutoff p h β then AddMonoidAlgebra.single (exponentSum l u)
        (stepProduct Z l fun β => cutoff p h β - u β) * constantOperator Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [orderedProduct, exponentSum, stepProduct, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [orderedProduct, mul_assoc, leadingFactor_mul_atom]
    by_cases hβ : u β ≤ cutoff p h β
    · rw [ite_eq_left hβ]
      have hc := orderedProduct_commutes Z (leadingFactor Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (cutoff p h β - u β))) l
        fun γ hγ => (single_commutes_leadingFactor Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases hTailInside : ∀ γ ∈ l, u γ ≤ cutoff p h γ
      · have hAllInside : ∀ γ ∈ β :: l, u γ ≤ cutoff p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, hTailInside γ hγ]
        rw [ite_eq_left hTailInside, ite_eq_left hAllInside, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [exponentSum, stepProduct]
      · rw [ite_eq_right hTailInside, ite_eq_right fun h' => hTailInside fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

-- Project 11 · P.M34782 · lines 233–271
-- Order by level so every correction avoids the coordinates already processed.
variable [Fintype ι]
def levelOrder (dep : ι → ℕ) : List (Coordinate dep) :=
  (Finset.univ : Finset (Coordinate dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def projectionPolynomial : OperatorPolynomial Z := orderedProduct Z (factor Z h) (levelOrder dep)

omit [DecidableEq ι] in
theorem levelOrder_perm : (levelOrder dep).Perm (Finset.univ : Finset (Coordinate dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem levelOrder_nodup : (levelOrder dep).Nodup := levelOrder_perm.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem mem_levelOrder (β : Coordinate dep) : β ∈ levelOrder dep :=
  levelOrder_perm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem levelOrder_sorted : (levelOrder dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : Coordinate dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (Coordinate dep)).toList
  unfold levelOrder
  simpa using this

theorem levelOrder_toFinset : (levelOrder dep).toFinset = Finset.univ := by
  ext β; simp [mem_levelOrder]

def slotWeight (p : ℕ) (β : Coordinate dep) : ι → ℝ := fun l => indicatorWeight {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem correction_avoids_processed {β : Coordinate dep} {S : Finset (Coordinate dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : Exponent dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := level_lt_of_correction Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

-- Project 11 · P.M34782 · lines 273–341 · adapted
-- Use erw to combine the two sums before estimating the difference of powers.
section Bounds
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : Coordinate dep → V)

theorem formalVariable_bound (β : Coordinate dep) (S : Finset (Coordinate dep)) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) (formalVariable Z β) (wt β) :=
  weightBound_variable β

theorem correction_bound {β : Coordinate dep} {S : Finset (Coordinate dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) (constantOperator Z (correction Z β)) x := by
  rw [correction, map_sum]
  refine weightBound_sum _ fun s hs => ?_
  rw [constantOperator_apply]
  refine weightBound_shift (Z.remainder_step β s) fun t => ?_
  rw [remainingWeight_add_unprocessed wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem step_slice_bound {β : Coordinate dep} {S : Finset (Coordinate dep)} (hβ : β ∉ S) (k v : ℕ) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (constantOperator Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : WeightBound Z.G wt (remainingWeight wt (insert β S)) (remainingWeight wt (insert β S))
      (constantOperator Z (Z.ν β ^ k)) 0 := by
    rw [constantOperator_apply]
    exact weightBound_shift (step_power_shifts Z β k) fun t => by
      rw [remainingWeight_add_processed wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (constantOperator Z (slice Z β v)) (-(v • wt β)) := by
    rw [constantOperator_apply, slice]
    exact weightBound_projection fun t ht => by
      rw [remainingWeight_insert wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem factor_bound {β : Coordinate dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (Coordinate dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (factor Z h β) 0 := by
  have hA := (formalVariable_bound Z wt β (insert β S)).sub
    (correction_bound Z wt (fun s hs => correction_avoids_processed Z hS hs) hwt)
  refine weightBound_sum _ fun v _ => ((hA.pow v).mul (step_slice_bound Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem leadingFactor_bound (β : Coordinate dep) {S : Finset (Coordinate dep)} (hβ : β ∉ S) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (leadingFactor Z h β) 0 :=
  weightBound_sum _ fun v _ => (((formalVariable_bound Z wt β (insert β S)).pow v).mul
    (step_slice_bound Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem factor_difference_bound {β : Coordinate dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (Coordinate dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S))
      (factor Z h β - leadingFactor Z h β) (wt β) := by
  have hd := fun s hs => correction_avoids_processed Z hS (β := β) (s := s) hs
  have hB := formalVariable_bound Z wt β (insert β S)
  have hA := hB.sub (correction_bound Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : WeightBound Z.G wt (remainingWeight wt (insert β S)) (remainingWeight wt (insert β S))
      (formalVariable Z β - constantOperator Z (correction Z β) - formalVariable Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact weightBound_zero.sub (correction_bound Z wt hd hwt)
  rw [factor, leadingFactor]
  erw [← Finset.sum_sub_distrib]
  refine weightBound_sum _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.pow_sub_pow hB hAB v).mul (step_slice_bound Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

-- Project 11 · P.M34782 · lines 343–414 · adapted
-- Induct on the list. Split the difference of products by distributivity.
theorem orderedProduct_bound (F : Coordinate dep → OperatorPolynomial Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β) 0)
    (l : List (Coordinate dep)) : ∀ S : Finset (Coordinate dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (S ∪ l.toFinset)) (orderedProduct Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [orderedProduct] using (weightBound_one fun _ => le_rfl :
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS hSorted hEarlier
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSorted
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) hSorted.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [hSorted.1 b hb, hEarlier γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => hEarlier γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [orderedProduct] using hl.mul hβ

theorem orderedProduct_difference_bound (F F₀ : Coordinate dep → OperatorPolynomial Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (Coordinate dep)) : ∀ S : Finset (Coordinate dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      WeightBound Z.G wt (remainingWeight wt S) (remainingWeight wt (S ∪ l.toFinset))
        (orderedProduct Z F l - orderedProduct Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [orderedProduct] using weightBound_zero
  | cons β l ih =>
    intro S hnd hS hSorted hEarlier
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hSorted
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have hEarlierInsert : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [hSorted.1 b hb, hEarlier γ hγ b (List.mem_cons_of_mem _ hb)]
    have hFresh := hS β (by simp)
    have hBefore : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => hEarlier γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem hSorted.2 hEarlierInsert
    have h₂ := orderedProduct_bound Z wt F₀ hF₀ l (insert β S) hnd.2 hmem hSorted.2 hEarlierInsert
    rw [e] at h₁ h₂
    have split : orderedProduct Z F (β :: l) - orderedProduct Z F₀ (β :: l) =
        (orderedProduct Z F l - orderedProduct Z F₀ l) * F β + orderedProduct Z F₀ l * (F β - F₀ β) := by
      simp only [orderedProduct]; rw [mul_sub, sub_mul, sub_add_sub_cancel]
    rw [split]
    exact ((h₁.mul (hF β S hFresh hBefore)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S hFresh hBefore)).mono (le_of_eq (add_zero _).symm))

theorem projectionPolynomial_bound
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    WeightBound Z.G wt (remainingWeight wt ∅) (remainingWeight wt Finset.univ) (projectionPolynomial Z h) 0 := by
  have := orderedProduct_bound Z wt (factor Z h)
    (fun β _ hβ hS => factor_bound Z h wt (hwt β) hβ hS) (levelOrder dep) ∅ levelOrder_nodup
    (by simp) levelOrder_sorted (by simp)
  rwa [Finset.empty_union, levelOrder_toFinset] at this
end Bounds

end Projections

end Projection

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
