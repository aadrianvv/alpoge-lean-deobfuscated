import RationalAbc.LocalEstimate.SlotProducts
import RationalAbc.LocalEstimate.TraceLimits

/-!
# Integer resolutions of the identity

P.M41338:65–70 allows infinitely many nonzero projections. Their
ranges have supremum top in the valued lattice. In particular this
is different from an algebraic direct sum with finite support.

For a finite set of columns, the partial sum of the corresponding
projections acts as the identity on their join. The joins are directed.
Intersecting with an arbitrary subspace gives the projection test
below. The same finite joins bound the rank of the difference between
two partial sums. Completeness in rank then constructs the operator
specified separately on each column.
-/

noncomputable section
open Filter Topology
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel ValuedSpace

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

structure IntegerResolution (M : ValuedSpace.{0} K) where
  π : ℤ → M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  orthogonal : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, operatorImage (π i) = (⊤ : M.Sub Unit)
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * subspaceLength (M := M) (operatorImage (π i))

namespace IntegerResolution
variable (G : IntegerResolution M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

def below (i : ℤ) : M.Sub Unit := ⨆ l < i, operatorImage (G.π l)

theorem proj_mul (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.orthogonal i j h]

private theorem sum_apply {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi (fun j _ h => G.orthogonal j i h), G.idem]

private theorem finite_kernel {s : Finset ℤ} (h : ∀ i ∈ s, f * G.π i = 0) :
    s.sup (fun i => operatorImage (G.π i)) ≤ Sub.comapEnd f (⊥ : M.Sub Unit) := by
  refine Finset.sup_le fun i hi => (Sub.gc_mapEnd_comapEnd f _ _).1 ?_
  rw [operatorImage, ← Sub.mapEnd_mul, h i hi, Sub.mapEnd_zero]

theorem projection_test {A B : M.Sub Unit} (h : ∀ i, A.mapEnd (G.π i) ≤ B) : A ≤ B := by
  let S := fun s : Finset ℤ => s.sup (fun i => operatorImage (G.π i))
  have mono : Monotone S := fun _ _ h => Finset.sup_mono h
  have top : ⨆ s, S s = (⊤ : M.Sub Unit) := by
    refine top_unique (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} ?_))
    exact Finset.le_sup (f := fun i => operatorImage (G.π i)) (Finset.mem_singleton_self i)
  have dec : A = ⨆ s, A ⊓ S s := by
    rw [← CompleteValuedLattice.inf_iSup_directed mono.directed_le, top, inf_top_eq]
  rw [dec]
  refine iSup_le fun s => ?_
  let P := ∑ j ∈ s, G.π j
  have ker : S s ≤ Sub.comapEnd (1 - P) (⊥ : M.Sub Unit) := by
    refine G.finite_kernel fun i hi => ?_
    rw [sub_mul, one_mul, show P * G.π i = G.π i from G.sum_apply hi, sub_self]
  have zero : (A ⊓ S s).mapEnd (1 - P) ≤ (⊥ : M.Sub Unit) :=
    (Sub.gc_mapEnd_comapEnd _ _ _).2 (inf_le_right.trans ker)
  have keep : (A ⊓ S s).mapEnd P ≤ B :=
    (Sub.mapEnd_mono P inf_le_left).trans (Sub.mapEnd_sum_le (fun i _ => h i))
  have combined := (Sub.mapEnd_add_le (1 - P) P (A ⊓ S s)).trans (sup_le (zero.trans bot_le) keep)
  rwa [sub_add_cancel, Sub.mapEnd_one] at combined

-- P.M41338:115–133
theorem image_columns (f : M.toSubmoduleModel.endomorphismAlgebra) :
    operatorImage f = ⨆ i, operatorImage (f * G.π i) := by
  have h := mapEnd_iSup (M := M) f (fun i => operatorImage (G.π i))
  rw [G.total] at h
  simpa only [operatorImage, Sub.mapEnd_mul] using h

theorem ext_columns (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  refine sub_eq_zero.1 (Sub.mapEnd_top_eq_bot_iff.1 ?_)
  change operatorImage (f - g) = ⊥
  rw [G.image_columns]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, operatorImage, Sub.mapEnd_zero]

theorem ext_rows (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (Sub.mapEnd_top_eq_bot_iff.1 (bot_unique (G.projection_test fun i => ?_)))
  rw [← Sub.mapEnd_mul, mul_sub, h, sub_self, Sub.mapEnd_zero]

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_rows fun a => G.ext_columns (h a)

theorem stable_of_blocks {A : M.Sub Unit} (h : ∀ i j, Stabilizes (G.π i * f * G.π j) A) :
    Stabilizes f A := by
  refine G.projection_test fun i => ?_
  rw [← Sub.mapEnd_mul]
  refine (Sub.gc_mapEnd_comapEnd _ _ _).2 (G.projection_test fun j => ?_)
  apply (Sub.gc_mapEnd_comapEnd _ _ _).1
  rw [← Sub.mapEnd_mul]
  exact h i j

private theorem rank_zero {f : M.toSubmoduleModel.endomorphismAlgebra}
    (h : subspaceLength (M := M) (operatorImage f) ≤ 0) : f = 0 :=
  Sub.mapEnd_top_eq_bot_iff.1 (CompleteValuedLattice.eq_bot_of_val_nonpos (L := M.Sub Unit) h)

-- Construct one operator with prescribed columns. The matrix of
-- coefficients can be infinite, but the remaining rank tends to zero.
theorem assemble (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) :
    ∃ u : M.toSubmoduleModel.endomorphismAlgebra, ∀ i, u * G.π i = a i * G.π i := by
  let F := fun n : ℕ => ∑ j ∈ Finset.Icc (-(n : ℤ)) n, a j * G.π j
  have fixed : ∀ (n : ℕ) (i : ℤ), i.natAbs ≤ n → F n * G.π i = a i * G.π i := by
    intro n i hi
    have mem : i ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.2 (by omega)
    unfold F
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i mem]
    · rw [mul_assoc, G.idem]
    · intro j _ h
      rw [mul_assoc, G.orthogonal j i h, mul_zero]
  have cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      subspaceLength (M := M) (operatorImage (F m - F n)) < ε := by
    intro ε hε
    obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt
      (L := M.Sub Unit) (fun i => operatorImage (G.π i)) hε
    rw [G.total, val_eq_dim, val_eq_dim] at hs
    refine ⟨s.sup Int.natAbs, fun m hm n hn => ?_⟩
    have hker := G.finite_kernel (s := s) (f := F m - F n) fun i hi => by
      have bound : i.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hi
      rw [sub_mul, fixed m i (bound.trans hm), fixed n i (bound.trans hn), sub_self]
    have rank := dim_eq_endo_add_ker (M := M) (F m - F n) (⊤ : M.Sub Unit)
    rw [top_inf_eq] at rank
    unfold operatorImage
    linarith [length_mono (M := M) hker]
  obtain ⟨u, hu⟩ := Endomorphisms.exists_limit_in_rank (M := M) F cauchy
  refine ⟨u, fun i => Eq.symm (sub_eq_zero.1 (rank_zero (M := M) ?_))⟩
  refine ge_of_tendsto hu ((eventually_ge_atTop i.natAbs).mono fun n hn => ?_)
  rw [← fixed n i hn, ← sub_mul]
  exact length_mono (M := M) (Sub.mapEnd_top_mul_le _ _)

-- P.M41338:135–142
def diagonal (f : ℤ → K) : M.toSubmoduleModel.endomorphismAlgebra :=
  (G.assemble fun i => f i • 1).choose

theorem diagonal_mul (f : ℤ → K) (i : ℤ) : G.diagonal f * G.π i = f i • G.π i := by
  rw [diagonal, (G.assemble fun i => f i • 1).choose_spec i, smul_one_mul]

theorem mul_diagonal (f : ℤ → K) (i : ℤ) : G.π i * G.diagonal f = f i • G.π i :=
  G.ext_columns fun j => by
    rw [mul_assoc, G.diagonal_mul, mul_smul_comm, smul_mul_assoc, G.proj_mul]
    split_ifs with h
    exacts [by rw [h], by simp]

-- P.M92882:16–24. If only finitely many middle indices can contribute,
-- insert the finite sum of their projections.
theorem mul_eq_zero (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine Sub.mapEnd_top_eq_bot_iff.1 (bot_unique ?_)
  rw [Sub.mapEnd_mul]
  refine (Sub.gc_mapEnd_comapEnd _ _ _).2 (G.projection_test fun i => ?_)
  apply (Sub.gc_mapEnd_comapEnd _ _ _).1
  rw [← Sub.mapEnd_mul, ← Sub.mapEnd_mul, h, Sub.mapEnd_zero]

theorem mul_eq_sum (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) :
    f * g = ∑ c ∈ s, f * G.π c * g := by
  have zero : (f - f * ∑ c ∈ s, G.π c) * g = 0 := by
    refine G.mul_eq_zero fun i => ?_
    rw [sub_mul, mul_assoc f (∑ c ∈ s, G.π c)]
    by_cases hi : i ∈ s
    · rw [G.sum_apply hi, sub_self, zero_mul]
    · rw [Finset.sum_mul, Finset.sum_eq_zero (fun j hj => G.orthogonal j i (by rintro rfl; contradiction)),
        mul_zero, sub_zero, h i hi]
  rwa [sub_mul, sub_eq_zero, Finset.mul_sum, Finset.sum_mul] at zero

theorem mul_eq_single (i : ℤ) (h : ∀ d ≠ i, f * G.π d * g = 0) :
    f * g = f * G.π i * g := by
  rw [G.mul_eq_sum {i} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem diagonal_block (φ ψ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.diagonal φ * f * G.diagonal ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.diagonal φ * f * G.diagonal ψ) * G.π b =
      G.π a * G.diagonal φ * f * (G.diagonal ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.mul_diagonal, G.diagonal_mul, smul_mul_assoc, smul_mul_smul_comm]

-- P.M92882:78–84. Matching lower spaces make the change of resolution
-- triangular and give an identity on the diagonal.
variable {G} {G' : IntegerResolution M} (h : ∀ i, G'.below i = G.below i)
include h

theorem triangular {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 := by
  have le : operatorImage (G'.π b) ≤ G.below a :=
    (le_iSup₂_of_le b hab le_rfl : operatorImage (G'.π b) ≤ G'.below a).trans (h a).le
  refine Sub.mapEnd_top_eq_bot_iff.1 (bot_unique ?_)
  rw [Sub.mapEnd_mul]
  refine (Sub.gc_mapEnd_comapEnd _ _ _).2 (le.trans (iSup₂_le fun i hi => ?_))
  apply (Sub.gc_mapEnd_comapEnd _ _ _).1
  rw [operatorImage, ← Sub.mapEnd_mul, G.orthogonal _ _ (ne_of_gt hi), Sub.mapEnd_zero]

theorem diagonal_id (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← G'.mul_eq_single i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [triangular h hd, zero_mul]
  · rw [mul_assoc, triangular (fun i => (h i).symm) hd, mul_zero]
end IntegerResolution
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
