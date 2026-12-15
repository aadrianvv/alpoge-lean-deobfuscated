import RationalAbc.LocalEstimate.VectorTranslations
import RationalAbc.LocalEstimate.BoxGrowth

/-!
# A finite model of twisted translation

P.M33397. Put one coefficient at each Witt monomial whose slot degrees
are at most b. For a tuple x write f for the polynomial it represents.
We want translation by ε to encode

    ξ ↦ U(ξ)⁻¹ U(ξ + ε) f(ξ + ε).

Evaluating the translation matrix gives only the coefficients in the
chosen box. The full polynomial can have terms outside that box.
The subspace exactTuples consists of tuples where the evaluation law
survives this truncation. On this subspace, cancellation of the two
middle operators gives the addition law for translations.

Set b β = s β + c p^(j β). The degree estimate in VectorTranslations
ensures exactness for every tuple supported in the smaller box s.
Take the join of its images by the coefficient matrices. This is an
admissible subspace, contains the smaller box, and is invariant under
all coefficients and the diagonal grid projections. The two basic
coefficient tests from lines 20–26 live in TraceEvaluation.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
attribute [local instance 2000] AddCommGroup.toAddCommMonoid AddCommMonoid.toAddMonoid AddMonoid.toAddZeroClass AddZeroClass.toZero

-- Project 11 · P.M33397
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open ValuedSpace SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {c : ℕ}

def DegreeBox (p : ℕ) (j s : B → ℕ) : Type := {I : WittCoordinates.WittMultiIndex (slotDepth j) // ∀ β, WittCoordinates.slotDegree p I β ≤ s β}
instance instFintypeDegreeBox (j s : B → ℕ) : Fintype (DegreeBox p j s) := (RationalAbcReading.LocalEstimate.finite_degree_box p (Fact.out : p.Prime).pos j s).fintype
def evaluateBox {s : B → ℕ} (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (x : DegreeBox p j s → M.toSubmoduleModel.W) : M.toSubmoduleModel.W :=
  ∑ I, WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ξ (MvPolynomial.monomial I.1 1) • x I
private def extendByZero {s : B → ℕ} (x : DegreeBox p j s → M.toSubmoduleModel.W) : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.W := ∑ I, Finsupp.single I.1 (x I)
private theorem evaluate_extendByZero {s : B → ℕ} (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (x : DegreeBox p j s → M.toSubmoduleModel.W) : VectorPolynomials.evaluate ξ (extendByZero x) = evaluateBox ξ x := by
  simp only [extendByZero, evaluateBox, map_sum, VectorPolynomials.evaluate_single]
private theorem extendByZero_inside {s : B → ℕ} (x : DegreeBox p j s → M.toSubmoduleModel.W) (I : DegreeBox p j s) : extendByZero x I.1 = x I := by
  rw [extendByZero, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem extendByZero_outside {s : B → ℕ} (x : DegreeBox p j s → M.toSubmoduleModel.W) {I : WittCoordinates.WittMultiIndex (slotDepth j)}
    (hI : ¬ ∀ β, WittCoordinates.slotDegree p I β ≤ s β) : extendByZero x I = 0 := by
  rw [extendByZero, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem eq_zero_of_evaluateBox {s : B → ℕ} {x : DegreeBox p j s → M.toSubmoduleModel.W} (h : ∀ ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p), evaluateBox ξ x = 0) : x = 0 := by
  have h0 : extendByZero x = 0 := zero_of_evaluations_zero _ fun ξ => (evaluate_extendByZero ξ x).trans (h ξ)
  funext I
  rw [← extendByZero_inside x I, h0]
  rfl
open Classical in
def CellGrid.coefficientProjection (w : CellGrid M j c) (s d : B → ℕ) : Matrix (DegreeBox p j s) (DegreeBox p j s) M.toSubmoduleModel.endomorphismAlgebra :=
  Matrix.diagonal fun I => w.G.projectGrid {h | ∀ β, h β * p ^ j β + s β = d β + WittCoordinates.slotDegree p I.1 β}

-- The witness only asserts the evaluation law on its invariant subspace.
structure CoefficientModel (w : CellGrid M j c) (s : B → ℕ) where
  𝕄 : M.Sub (DegreeBox p j fun β => s β + c * p ^ j β)
  τ : WittCoordinates.WittMultiIndex (slotDepth j) →₀ Matrix (DegreeBox p j fun β => s β + c * p ^ j β) (DegreeBox p j fun β => s β + c * p ^ j β) M.toSubmoduleModel.endomorphismAlgebra
  base : ∀ x, (∀ I, ¬ (∀ β, WittCoordinates.slotDegree p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  invariant_coefficients : ∀ J, 𝕄.mapEndMatrix (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, endMatrixAction (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p),
    evaluateBox ξ (τ.sum fun J t => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ε (MvPolynomial.monomial J 1) • endMatrixAction t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) x)
  invariant_grid : ∀ d, 𝕄.mapEndMatrix (w.coefficientProjection _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, endMatrixAction (τ J) (endMatrixAction (w.coefficientProjection _ d) x) = endMatrixAction (w.coefficientProjection _ (d + WittCoordinates.slotDegree p J)) (endMatrixAction (τ J) x)

section Proof
open VectorPolynomials
variable (w : CellGrid M j c) {b : B → ℕ}

private theorem diagonal_action {_ : DecidableEq (DegreeBox p j b)} (f : DegreeBox p j b → M.toSubmoduleModel.endomorphismAlgebra) (x : DegreeBox p j b → M.toSubmoduleModel.W)
    (I : DegreeBox p j b) : endMatrixAction (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [endMatrixAction_apply, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem coefficientProjection_apply (d : B → ℕ) (x : DegreeBox p j b → M.toSubmoduleModel.W) (I : DegreeBox p j b) : endMatrixAction (w.coefficientProjection b d) x I =
    (w.G.projectGrid {h | ∀ β, h β * p ^ j β + b β = d β + WittCoordinates.slotDegree p I.1 β}).1 (x I) := by
  rw [CellGrid.coefficientProjection, diagonal_action]

private def actOnTuple (x : DegreeBox p j b → M.toSubmoduleModel.W) :
    Matrix (DegreeBox p j b) (DegreeBox p j b) M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure p] (DegreeBox p j b → M.toSubmoduleModel.W) where
  toFun t := endMatrixAction t x
  map_add' t t' := by
    funext I
    simp [endMatrixAction_apply, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [endMatrixAction_apply, Finset.smul_sum]

variable (b) in
open Classical in
-- Both matrix indices range over the same finite box.
private def translationMatrix : WittCoordinates.WittMultiIndex (slotDepth j) →₀ Matrix (DegreeBox p j b) (DegreeBox p j b) M.toSubmoduleModel.endomorphismAlgebra :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : DegreeBox p j b => (translatedAction w I.1).support)
    (fun J => Matrix.of fun I' I => translatedAction w I.1 J I'.1) fun J h => by
      by_contra hSupport
      refine h (Matrix.ext fun I' I => ?_)
      have : translatedAction w I.1 J = 0 := by
        by_contra hNonzero
        exact hSupport (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 hNonzero⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem translationMatrix_entry (J : WittCoordinates.WittMultiIndex (slotDepth j)) (I' I : DegreeBox p j b) : translationMatrix w b J I' I = translatedAction w I.1 J I'.1 := rfl

private def translateBox (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : Module.End (PrimeFieldClosure p) (DegreeBox p j b → M.toSubmoduleModel.W) := endMatrixAction (evaluate ε (translationMatrix w b))

private theorem translateBox_eq_sum (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (x : DegreeBox p j b → M.toSubmoduleModel.W) : translateBox w ε x =
    (translationMatrix w b).sum fun J t => WittCoordinates.ev (PrimeFieldClosure p) (slotDepth j) ε (MvPolynomial.monomial J 1) • endMatrixAction t x := by
  change actOnTuple x (evaluate ε (translationMatrix w b)) = _
  rw [evaluate_eq_sum, map_finsuppSum]
  simp only [map_smul]
  rfl

private def applyEnd (v : M.toSubmoduleModel.W) : M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure p] M.toSubmoduleModel.W :=
  LinearMap.applyₗ v ∘ₗ M.toSubmoduleModel.endomorphismAlgebra.val.toLinearMap

private def fullTranslation (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (y : DegreeBox p j b → M.toSubmoduleModel.W) : WittCoordinates.WittMultiIndex (slotDepth j) →₀ M.toSubmoduleModel.W :=
  ∑ I, Finsupp.mapRange (applyEnd (y I)) (map_zero _) (evaluate ε (translatedAction w I.1))

private theorem fullTranslation_apply (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (y : DegreeBox p j b → M.toSubmoduleModel.W) (I' : WittCoordinates.WittMultiIndex (slotDepth j)) :
    fullTranslation w ε y I' = ∑ I, (evaluate ε (translatedAction w I.1) I').1 (y I) := by
  rw [fullTranslation, Finsupp.finsetSum_apply]
  rfl

private theorem evaluate_fullTranslation (ξ ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (y : DegreeBox p j b → M.toSubmoduleModel.W) :
    evaluate ξ (fullTranslation w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) y) := by
  simp only [fullTranslation, evaluateBox, map_sum, ← map_evaluate, evaluate_translatedAction, map_smul]
  rfl

private theorem translateBox_apply (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (y : DegreeBox p j b → M.toSubmoduleModel.W) (I' : DegreeBox p j b) :
    translateBox w ε y I' = fullTranslation w ε y I'.1 := by
  rw [fullTranslation_apply, translateBox, endMatrixAction_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (PrimeFieldClosure p) M.toSubmoduleModel.endomorphismAlgebra I' I (evaluate ε (translationMatrix w b)) =
      Finsupp.lapply (R := PrimeFieldClosure p) I'.1 (evaluate ε (translatedAction w I.1)) := by
    rw [map_evaluate, map_evaluate]
    exact congrArg (evaluate ε) (Finsupp.ext fun J => translationMatrix_entry w J I' I)
  exact congrArg (fun a : M.toSubmoduleModel.endomorphismAlgebra => a.1 (y I)) e

private theorem translateBox_eq_of_evaluations {ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)} {y z : DegreeBox p j b → M.toSubmoduleModel.W}
    (h : ∀ ξ, evaluateBox ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) y)) : translateBox w ε y = z := by
  have e : fullTranslation w ε y = extendByZero z := ext_of_evaluate_eq (p := p) fun ξ => by rw [evaluate_fullTranslation, evaluate_extendByZero, h]
  funext I'
  rw [translateBox_apply, e, extendByZero_inside]

private theorem translateBox_zero (y : DegreeBox p j b → M.toSubmoduleModel.W) : translateBox w 0 y = y :=
  translateBox_eq_of_evaluations w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem translationMatrix_zero (y : DegreeBox p j b → M.toSubmoduleModel.W) : endMatrixAction (translationMatrix w b 0) y = y := by
  rw [← evaluate_zero (p := p) (K := PrimeFieldClosure p) (translationMatrix w b)]
  exact translateBox_zero w y

private theorem evaluateBox_add (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (x y : DegreeBox p j b → M.toSubmoduleModel.W) : evaluateBox ξ (x + y) = evaluateBox ξ x + evaluateBox ξ y := by
  simp only [evaluateBox, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem evaluateBox_smul (ξ : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) (r : PrimeFieldClosure p) (x : DegreeBox p j b → M.toSubmoduleModel.W) :
    evaluateBox ξ (r • x) = r • evaluateBox ξ x := by
  simp only [evaluateBox, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
-- Exactness is an extra condition before taking the invariant span.
private def exactTuples : Submodule (PrimeFieldClosure p) (DegreeBox p j b → M.toSubmoduleModel.W) where
  carrier := {y | ∀ ξ ε, evaluateBox ξ (translateBox w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evaluateBox (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, evaluateBox_add, evaluateBox_add, map_add, hx, hy]
  zero_mem' ξ ε := by simp [evaluateBox]
  smul_mem' r x hx ξ ε := by rw [map_smul, evaluateBox_smul, evaluateBox_smul, map_smul, hx]

private theorem translateBox_add {y : DegreeBox p j b → M.toSubmoduleModel.W} (hy : y ∈ exactTuples w b) (ε ε' : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) :
    translateBox w ε' (translateBox w ε y) = translateBox w (ε' + ε) y := by
  refine translateBox_eq_of_evaluations w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem translateBox_mem_exactTuples {y : DegreeBox p j b → M.toSubmoduleModel.W} (hy : y ∈ exactTuples w b) (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) :
    translateBox w ε y ∈ exactTuples w b := fun ξ ε' => by
  rw [translateBox_add w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem coeff_mem_of_translates {N : Submodule (PrimeFieldClosure p) (DegreeBox p j b → M.toSubmoduleModel.W)} {y : DegreeBox p j b → M.toSubmoduleModel.W}
    (h : ∀ ε, translateBox w ε y ∈ N) (J : WittCoordinates.WittMultiIndex (slotDepth j)) : endMatrixAction (translationMatrix w b J) y ∈ N := map_coeff_mem (p := p) (actOnTuple y) h J

private theorem translate_mem_of_coeffs {N : Submodule (PrimeFieldClosure p) (DegreeBox p j b → M.toSubmoduleModel.W)} {y : DegreeBox p j b → M.toSubmoduleModel.W}
    (h : ∀ J, endMatrixAction (translationMatrix w b J) y ∈ N) (ε : WittCoordinates.CoordinateFamily p B (PrimeFieldClosure p)) : translateBox w ε y ∈ N := map_evaluate_mem (actOnTuple y) h ε

private theorem mem_exactTuples_of_support {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : DegreeBox p j b → M.toSubmoduleModel.W}
    (hy : ∀ I, ¬ (∀ β, WittCoordinates.slotDegree p I.1 β ≤ s β) → y I = 0) : y ∈ exactTuples w b := fun ξ ε => by
  rw [← evaluate_fullTranslation, ← evaluate_extendByZero]
  congr 1
  ext I'
  by_cases hI' : ∀ β, WittCoordinates.slotDegree p I' β ≤ b β
  · exact (extendByZero_inside _ ⟨I', hI'⟩).trans (translateBox_apply w ε y ⟨I', hI'⟩)
  rw [extendByZero_outside _ hI', fullTranslation_apply]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, WittCoordinates.slotDegree p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : WittCoordinates.slotDegree p I.1 β + c * p ^ j β < WittCoordinates.slotDegree p I' β := by have := hI β; have := hb β; omega
    have h0 : evaluate ε (translatedAction w I.1) I' = 0 :=
      map_evaluate_mem (N := ⊥) (Finsupp.lapply (R := PrimeFieldClosure p) I') (fun J => translatedAction_eq_zero w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem project_translated_coeff (J : WittCoordinates.WittMultiIndex (slotDepth j)) (d : B → ℕ) (x : DegreeBox p j b → M.toSubmoduleModel.W) :
    endMatrixAction (w.coefficientProjection b d) (endMatrixAction (translationMatrix w b J) x) = endMatrixAction (translationMatrix w b J) fun I =>
      (w.G.projectGrid {h | ∀ β, h β * p ^ j β + WittCoordinates.slotDegree p J β + b β = d β + WittCoordinates.slotDegree p I.1 β}).1 (x I) := by
  funext I'
  rw [coefficientProjection_apply, endMatrixAction_apply, endMatrixAction_apply, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, translationMatrix_entry]
  refine congrArg (fun a : M.toSubmoduleModel.endomorphismAlgebra => a.1 (x I)) (commute_grid_projection w.G fun h' h hNonzero => forall_congr' fun β => ?_).symm
  have := translatedAction_degree w hNonzero β
  omega

open Classical in
private def innerBox (M : ValuedSpace.{0} (PrimeFieldClosure p)) (s b : B → ℕ) : M.Sub (DegreeBox p j b) :=
  Sub.mapEndMatrix (Matrix.diagonal fun I : DegreeBox p j b => if ∀ β, WittCoordinates.slotDegree p I.1 β ≤ s β then 1 else 0) ⊤

private theorem mem_innerBox {s : B → ℕ} {x : DegreeBox p j b → M.toSubmoduleModel.W} :
    x ∈ (innerBox M s b).1 ↔ ∀ I, ¬ (∀ β, WittCoordinates.slotDegree p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [diagonal_action, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [diagonal_action]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def coefficientSpan (s : B → ℕ) : M.Sub (DegreeBox p j b) :=
  (translationMatrix w b).support.sup fun J => (innerBox M s b).mapEndMatrix (translationMatrix w b J)

private theorem coeff_mem_coefficientSpan {s : B → ℕ} {x : DegreeBox p j b → M.toSubmoduleModel.W} (hx : x ∈ (innerBox M s b).1)
    (J : WittCoordinates.WittMultiIndex (slotDepth j)) : endMatrixAction (translationMatrix w b J) x ∈ (coefficientSpan w b s).1 := by
  by_cases hSupport : J ∈ (translationMatrix w b).support
  · exact Finset.le_sup (f := fun J => (innerBox M s b).mapEndMatrix (translationMatrix w b J)) hSupport ⟨x, hx, rfl⟩
  · change actOnTuple x (translationMatrix w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 hSupport, map_zero]
    exact zero_mem _

private theorem coefficientSpan_le {s : B → ℕ} {N : Submodule (PrimeFieldClosure p) (DegreeBox p j b → M.toSubmoduleModel.W)}
    (h : ∀ x ∈ (innerBox M s b).1, ∀ J, endMatrixAction (translationMatrix w b J) x ∈ N) : (coefficientSpan w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (DegreeBox p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

-- Choose the span of the coefficient images of the inner box.
theorem exists_coefficientModel (w : CellGrid M j c) (s : B → ℕ) : Nonempty (CoefficientModel w s) := by
  have hInner : ∀ x ∈ (innerBox M s fun β => s β + c * p ^ j β).1, x ∈ exactTuples w _ := fun x hx =>
    mem_exactTuples_of_support w (fun _ => le_rfl) (mem_innerBox.1 hx)
  refine ⟨⟨coefficientSpan w _ s, translationMatrix w _, fun x hx => ?_, fun J => ?_, fun x _ => translationMatrix_zero w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← translationMatrix_zero w x]
    exact coeff_mem_coefficientSpan w (mem_innerBox.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (coefficientSpan_le w fun x hx => coeff_mem_of_translates w fun ε => ?_)
    refine coeff_mem_of_translates w (fun ε' => ?_) J
    rw [translateBox_add w (hInner x hx)]
    exact translate_mem_of_coeffs w (coeff_mem_coefficientSpan w hx) _
  · rw [← translateBox_eq_sum]
    exact coefficientSpan_le w (fun x hx => coeff_mem_of_translates w (translateBox_mem_exactTuples w (hInner x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (coefficientSpan_le w fun x hx J => ?_)
    rw [Submodule.mem_comap, project_translated_coeff]
    exact coeff_mem_coefficientSpan w (mem_innerBox.2 fun I hI => by rw [mem_innerBox.1 hx I hI, map_zero]) J
  · rw [project_translated_coeff]
    congr 1
    funext I
    rw [coefficientProjection_apply]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end LinearSystems.Coordinates.GaussianGrid

end RationalAbcReading.LocalGeometry
end
