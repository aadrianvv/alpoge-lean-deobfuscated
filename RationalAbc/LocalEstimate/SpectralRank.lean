import Mathlib.Analysis.Normed.Group.InfiniteSum
import RationalAbc.LocalEstimate.IntegerResolution

/-!
# Summing operators by the lengths of their images

Archive P.M09775:24–33,43–61 and P.M41338:42–48,60–63.
Here rank means the real-valued length of the image. Additivity is
unnecessary. Subadditivity supplies a seminorm, and completeness in
that seminorm follows from the graph argument in TraceLimits.

In particular, summability of the ranks makes the net of finite
partial sums converge in rank. We only use the seminormed group
instance inside this proof.
-/

noncomputable section
open Filter Topology
namespace RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace ValuedSpace

def operatorRank (f : M.toSubmoduleModel.endomorphismAlgebra) : ℝ :=
  subspaceLength (M := M) (Sub.mapEnd f (⊤ : M.Sub Unit))

theorem operatorRank_nonneg (f : M.toSubmoduleModel.endomorphismAlgebra) : 0 ≤ operatorRank f :=
  length_nonneg (M := M) (Sub.mapEnd f (⊤ : M.Sub Unit))

theorem operatorRank_eq_zero {f : M.toSubmoduleModel.endomorphismAlgebra} :
    operatorRank f = 0 ↔ f = 0 :=
  ⟨fun h => Sub.mapEnd_top_eq_bot_iff.1 (CompleteValuedLattice.eq_bot_of_val_nonpos (L := M.Sub Unit) h.le),
    fun h => by rw [operatorRank, h, Sub.mapEnd_zero, dim_bot]⟩

theorem operatorRank_add_le (f g : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorRank (f + g) ≤ operatorRank f + operatorRank g :=
  (length_mono (M := M) (Sub.mapEnd_add_le f g (⊤ : M.Sub Unit))).trans (length_sup_le _ _)

theorem operatorRank_neg (f : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorRank (-f) = operatorRank f := by rw [operatorRank, Sub.mapEnd_neg, operatorRank]

theorem operatorRank_mul_le (f g : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorRank (f * g) ≤ operatorRank f ∧ operatorRank (f * g) ≤ operatorRank g :=
  ⟨length_mono (M := M) (Sub.mapEnd_top_mul_le f g),
    by rw [operatorRank, Sub.mapEnd_mul]; exact length_mapEnd_le f _⟩

private def rankSeminorm (M : ValuedSpace.{0} K) : AddGroupSeminorm M.toSubmoduleModel.endomorphismAlgebra where
  toFun := operatorRank
  map_zero' := operatorRank_eq_zero.2 rfl
  add_le' := operatorRank_add_le
  neg' := operatorRank_neg

theorem exists_sum_in_rank {J : Type*} (f : J → M.toSubmoduleModel.endomorphismAlgebra)
    (h : Summable fun j => operatorRank (f j)) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra,
      Tendsto (fun s : Finset J => operatorRank (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (rankSeminorm M).toSeminormedAddCommGroup
  have : CompleteSpace M.toSubmoduleModel.endomorphismAlgebra :=
    Metric.complete_of_cauchySeq_tendsto fun a ha => by
      simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
      exact (Endomorphisms.exists_limit_in_rank (M := M) a ha).imp fun g hg =>
        tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩

end ValuedSpace

namespace Coordinates.GaussianGrid
open ValuedSpace

variable {e f : M.toSubmoduleModel.endomorphismAlgebra}

theorem operatorImage_mul (f g : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorImage (f * g) = (operatorImage g).mapEnd f := Sub.mapEnd_mul f g ⊤

theorem operatorImage_mul_le (f g : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorImage (f * g) ≤ operatorImage f := Sub.mapEnd_top_mul_le f g

theorem operatorImage_eq_bot : operatorImage f = ⊥ ↔ f = 0 := Sub.mapEnd_top_eq_bot_iff

theorem operatorImage_le_iff_mul (he : e * e = e) : operatorImage f ≤ operatorImage e ↔ e * f = f :=
  Sub.mapEnd_top_le_iff_left_mul he

theorem mapEnd_le_operatorImage (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) :
    S.mapEnd f ≤ operatorImage f := Sub.mapEnd_mono f le_top

theorem length_operatorImage (f : M.toSubmoduleModel.endomorphismAlgebra) :
    subspaceLength (M := M) (operatorImage f) = operatorRank f := rfl

theorem eq_zero_of_rank_bound {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, operatorRank f ≤ r n) : f = 0 :=
  operatorRank_eq_zero.1 (le_antisymm (ge_of_tendsto hr h) (operatorRank_nonneg f))

end Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry.LinearSystems
