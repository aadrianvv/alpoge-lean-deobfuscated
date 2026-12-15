import RationalAbc.LocalEstimate.ValuedSubspaces
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A matrix presentation of the span of pure tensors

Project 11, P.M87291. Let b be a subspace of the scalar coordinate
space K^ι, and U an admissible subspace in one coordinate of the
valued space. In a tuple indexed by ι, take all vectors with entries
vᵢ • w for v in b and w in U. Their linear span is the object of interest.

Choose a matrix t whose columns form a basis of b, with a left inverse s.
The composite t s acts as the identity on b. Applied to r copies of U,
where r is the dimension of b, the image of t is exactly the desired
span. The zero kernel gives its length as r times the length of U.

For a test independent of the basis, require each coordinate to lie in U
and each scalar tuple obtained by applying a single linear functional to
lie in b. Then t s fixes every such scalar tuple. Linear functionals
separate points, so t s fixes the original tuple as well.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M87291
open scoped BigOperators
namespace LinearSystems.Coordinates.GaussianGrid.SubquotientAction
open ValuedSpace SubmoduleModel Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure SplitPresentation (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  column_mem : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem exists_splitPresentation (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), SplitPresentation b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hv => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section TensorCoordinates
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem matrixAction_smul_vector (t : Matrix κ ι K) (v : ι → K) (w : W) : matrixAction W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [matrixAction_apply, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem matrixAction_eq_sum_columns (t : Matrix κ ι K) (y : ι → W) : matrixAction W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [matrixAction_apply]

theorem dual_matrixAction (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (matrixAction W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [matrixAction_apply, mulVec, dotProduct]
end TensorCoordinates

variable {M : ValuedSpace.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev tensorSpan (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSubmoduleModel.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSubmoduleModel.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem smul_vector_mem_pow {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSubmoduleModel.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.mem_pow_iff.2 fun i => U.1.smul_mem (v i) hw

theorem SplitPresentation.image_eq_tensorSpan (h : SplitPresentation b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = tensorSpan b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [matrixAction_eq_sum_columns]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.column_mem j, y j, Sub.mem_pow_iff.1 hy j, rfl⟩
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨_, smul_vector_mem_pow (s *ᵥ v) hw, by rw [matrixAction_smul_vector, h.fix v hv]⟩

theorem SplitPresentation.length_image (h : SplitPresentation b t s) (U : M.Sub Unit) : subspaceLength ((U.pow (Fin r)).map t : M.Sub ι) = r * subspaceLength U := by
  have ker : (Sub.comap2 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : matrixAction M.toSubmoduleModel.W t y = 0 := hy
    have := congrArg (matrixAction M.toSubmoduleModel.W s) e
    rwa [matrixAction_comp_apply, h.left_inv, matrixAction_one_apply, map_zero] at this
  have := length_eq_map_add_kernel t (U.pow (Fin r))
  rw [ker, inf_bot_eq, dim_bot, add_zero, length_pow, Fintype.card_fin] at this
  exact this.symm

-- The reverse implication applies the dual separation test in each coordinate.
theorem mem_tensorSpan_iff {U : M.Sub Unit} {x : ι → M.toSubmoduleModel.W} :
    x ∈ tensorSpan b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSubmoduleModel.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := exists_splitPresentation b
  rw [← h.image_eq_tensorSpan]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.map_pow_le t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [dual_matrixAction, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.column_mem j)
  · rintro ⟨hx, hl⟩
    refine ⟨matrixAction _ s x, Sub.map_pow_le s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := dual_matrixAction l t (matrixAction _ s x)
    rw [dual_matrixAction l s, h.fix _ (hl l)] at e
    exact congrFun e i

end LinearSystems.Coordinates.GaussianGrid.SubquotientAction

end RationalAbcReading.LocalGeometry
end
