import RationalAbc.LocalEstimate.GridCoefficients
import RationalAbc.LocalEstimate.GridRealization
import Mathlib.Tactic.Group

/-!
# A graded action on the scaled coefficient space

P.M78226. A coefficient indexed by I over source cell h contributes to
the target cell d given coordinatewise by

    d = h p^j + b − slotDegree(I).

The degree of I never exceeds the box bound b, so no truncation occurs
in this subtraction. Grouping the original projectors by fibers of this
map gives orthogonal projectors on the scaled space. The coefficient
matrices preserve the defining subspace and descend to operators there.
Testing against all polynomial evaluations recovers the group law.

P.M19940. A target cell can only see source labels with h p^j ≤ d ≤
h p^j + b. For the movement estimate the defect of the given action
gives the different cutoff h p^j ≤ d + c p^j. First prove it for
evaluations, then recover each coefficient in that grid space.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M78226
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GridRealization
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem evaluateBox_sub (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (x x' : DegreeBox p j s → M.toSubmoduleModel.W) : evaluateBox ξ (x - x') = evaluateBox ξ x - evaluateBox ξ x' := by
  simp only [evaluateBox, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem eq_of_evaluateBox {x x' : DegreeBox p j s → M.toSubmoduleModel.W} (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), evaluateBox ξ x = evaluateBox ξ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_evaluateBox fun ξ => by rw [evaluateBox_sub, h, sub_self])

theorem evaluateBox_applyEnd (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (f : M.toSubmoduleModel.endomorphismAlgebra) (x : DegreeBox p j s → M.toSubmoduleModel.W) :
    evaluateBox ξ (fun I => f.1 (x I)) = f.1 (evaluateBox ξ x) := by
  simp only [evaluateBox, map_sum, map_smul]

theorem evaluateBox_mem {S : M.Sub Unit} {x : DegreeBox p j s → M.toSubmoduleModel.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : (fun _ : Unit => evaluateBox ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [evaluateBox, Finset.sum_apply, Pi.smul_apply]) sum

theorem coeff_mem_gridSpace {ι : Type} (G : GridProjections M ι) {H : Set ι} {x : DegreeBox p j s → M.toSubmoduleModel.W}
    (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), (fun _ : Unit => evaluateBox ξ x) ∈ (G.gridSpace H).1) (I : DegreeBox p j s) :
    (fun _ : Unit => x I) ∈ (G.gridSpace H).1 :=
  (mem_gridSpace_iff G).2 (congrFun (eq_of_evaluateBox fun ξ => (evaluateBox_applyEnd ξ (G.projectGrid H) x).trans ((mem_gridSpace_iff G).1 (h ξ))) I)
end Values

section Degree
variable (w : CellGrid M j c) {s : B → ℕ}

theorem projection_apply (d : B → ℕ) (x : DegreeBox p j s → M.toSubmoduleModel.W) (I : DegreeBox p j s) : endMatrixAction (w.coefficientProjection s d) x I =
    (w.G.projectGrid {h | ∀ β, h β * p ^ j β + s β = d β + WittCoordinates.slotDegree p I.1 β}).1 (x I) := by
  classical
  rw [endMatrixAction_apply, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [CellGrid.coefficientProjection, Matrix.diagonal_apply_eq]
  · rw [CellGrid.coefficientProjection, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def shiftedDegree (I : DegreeBox p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - WittCoordinates.slotDegree p I.1 β

theorem projection_apply_fiber (d : B → ℕ) (x : DegreeBox p j s → M.toSubmoduleModel.W) (I : DegreeBox p j s) :
    endMatrixAction (w.coefficientProjection s d) x I = (w.G.projectGrid {h | shiftedDegree I h = d}).1 (x I) := by
  have hFiber : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittCoordinates.slotDegree p I.1 β} = {h | shiftedDegree I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, shiftedDegree, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [projection_apply, hFiber]

omit [Fintype B] [Fact p.Prime] in
theorem shiftedDegree_bounds (I : DegreeBox p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ shiftedDegree I h β ∧ shiftedDegree I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [shiftedDegree]
  omega

variable {A : M.Sub (DegreeBox p j s)} {r : ℝ} (Z : ScaledSubspace A r)

theorem exists_inducedGrid (hA : ∀ d, A.mapEndMatrix (w.coefficientProjection s d) ≤ A) :
    ∃ G : GridProjections Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = endMatrixAction (w.coefficientProjection s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.coefficientProjection s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ shiftedDegree (Finset.univ : Finset (DegreeBox p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.operator_ext fun y => funext fun I => by
    have zero : w.G.projectGrid {h | shiftedDegree I h = d} = 0 := projectGrid_eq_zero w.G fun h hh (e : shiftedDegree I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, projection_apply_fiber, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.projectGrid ({h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← projectGrid_apply_twice, ← projection_apply_fiber, ← projection_apply_fiber, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.operator_ext fun y => funext fun I => ?_,
    fun d d' hd => Z.operator_ext fun y => funext fun I => ?_, Z.operator_ext fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, projection_apply_fiber]
  · have empty : {h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, projectGrid_empty]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_projectGrid_fibers w.G (shiftedDegree I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, projection_apply_fiber]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : CellGrid M j c} {s : B → ℕ} (C : CoefficientModel w s) {r : ℝ} (Z : ScaledSubspace C.𝕄 r)

structure RealizesAction (a : GradedAction Z.N j) : Prop where
  rep_projection : ∀ d y, Z.rep ((a.G.π d).1 y) = endMatrixAction (w.coefficientProjection _ d) (Z.rep y)
  val : ∀ (ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) y,
    evaluateBox ξ (Z.rep ((evaluateAction a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) (Z.rep y))

theorem exists_inducedCoefficients : ∃ T : WittCoordinates.WittMultiIndex (slotDepth j) →₀ Z.N.toSubmoduleModel.endomorphismAlgebra,
    (∀ J y, Z.rep ((T J).1 y) = endMatrixAction (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) y,
      evaluateBox ξ (Z.rep ((evaluateAction T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.invariant_coefficients J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun hOutside => Z.operator_ext fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 hOutside]
    exact funext fun I => by simp [endMatrixAction_apply]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), evaluateAction, WittCoordinates.operatorValue, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem exists_gradedAction : ∃ a : GradedAction Z.N j, RealizesAction C Z a := by
  obtain ⟨G, hG⟩ := exists_inducedGrid w Z C.invariant_grid
  obtain ⟨T, hT, val⟩ := exists_inducedCoefficients C Z
  refine ⟨⟨G, T, ⟨Z.operator_ext fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.operator_ext fun y => eq_of_evaluateBox fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((evaluateAction T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.operator_ext fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end LinearSystems.Coordinates.GaussianGrid.GridRealization
end

-- Project 11 · P.M19940
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.GridRealization
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ}
  {w : CellGrid M j c} {s : B → ℕ} {C : CoefficientModel w s} {r : ℝ} {Z : ScaledSubspace C.𝕄 r} {a : GradedAction Z.N j}

namespace RealizesAction
variable (ha : RealizesAction C Z a)
include ha

theorem rep_mem_fiber {d : B → ℕ} {y : Z.N.toSubmoduleModel.W} (hy : (fun _ : Unit => y) ∈ (a.G.gridSpace {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.gridSpace {h | shiftedDegree I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [mem_gridSpace_iff, a.G.projectGrid_singleton] at hy
  rw [← fixed, ha.rep_projection, projection_apply_fiber]
  exact projectGrid_mem _ _ _

theorem le_lift {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.gridSpace {d} ≤ Z.lift (w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.gridSpace_mono ?_ (ha.rep_mem_fiber hy I)
  rintro h rfl - β
  exact ⟨(shiftedDegree_bounds I h β).1, (shiftedDegree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_le {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.gridSpace H) ≤
    a.G.gridSpace {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine mem_gridSpace_of_vanishes a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | shiftedDegree I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(shiftedDegree_bounds I h β).1, (shiftedDegree_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.rep_projection, projection_apply_fiber, ← (mem_gridSpace_iff w.G).1 ((Z.mem_lift _ y).1 hy I), projectGrid_apply_twice, empty, projectGrid_empty, map_zero]
  rfl

theorem move (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (d : B → ℕ) : (a.G.gridSpace {d}).mapEnd (evaluateAction a.T ε) ≤
    Z.lift ((w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).mapEnd (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.gridSpace_mono ?_ (ha.rep_mem_fiber hy I)
    rintro h rfl - β
    exact (shiftedDegree_bounds I h β).1
  have values : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p),
      (fun _ : Unit => evaluateBox ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((evaluateAction a.T ε).1 (y ())) I)) ∈
        (w.G.gridSpace {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [evaluateBox_applyEnd, ha.val]
    refine map_mem_gridSpace_of_blocks w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (evaluateBox_mem low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.defect_bound ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, coeff_mem_gridSpace w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end RealizesAction

end LinearSystems.Coordinates.GaussianGrid.GridRealization
end

end RationalAbcReading.LocalGeometry

end
