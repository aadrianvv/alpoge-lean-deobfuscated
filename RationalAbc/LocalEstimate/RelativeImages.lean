import RationalAbc.LocalEstimate.RelativeSpace

/-!
# Images of subspaces under a measured endomorphism

Project 11, P.M50951. Reading of Alpöge–Anonymous–Claude.
The image of an idempotent is its fixed space. Commuting idempotents
therefore intersect by multiplication, and e and 1 − e have complementary
images. The second section uses the kernel formula to bound the change
of length and shows that an eventual error of length tending to zero
can be removed from an inclusion.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter Topology
open scoped BigOperators
namespace LinearSystems
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem mapEnd_le_iff {f : M.endomorphismAlgebra} {A B : M.Sub ι} :
    A.mapEnd f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem mapEnd_sup (f : M.endomorphismAlgebra) (A B : M.Sub ι) : (A ⊔ B).mapEnd f = A.mapEnd f ⊔ B.mapEnd f :=
  (gc_mapEnd_comapEnd f).l_sup

theorem mapEnd_bot (f : M.endomorphismAlgebra) : (⊥ : M.Sub ι).mapEnd f = ⊥ := (gc_mapEnd_comapEnd f).l_bot

theorem mapEnd_smul_le (c : R) (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (c • f) ≤ A.mapEnd f :=
  mapEnd_le_iff.2 fun x hx => (A.mapEnd f).1.smul_mem c ⟨x, hx, rfl⟩

theorem mapEnd_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.endomorphismAlgebra, A.mapEnd (-g) ≤ A.mapEnd g := fun g => by simpa using mapEnd_smul_le (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem mapEnd_sub_le (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f - g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rw [sub_eq_add_neg, ← mapEnd_neg g]
  exact mapEnd_add_le f (-g) A

theorem mapEnd_sum_le {J : Type*} {s : Finset J} {f : J → M.endomorphismAlgebra} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.mapEnd (f j) ≤ B) : A.mapEnd (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.mapEnd g ≤ B) (fun g g' hg hg' => (mapEnd_add_le g g' A).trans (sup_le hg hg'))
    ((mapEnd_zero A).trans_le bot_le) h

theorem mapEnd_top_mul_le (f g : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact mapEnd_mono f le_top

theorem mapEnd_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot2.1 (mapEnd_le_iff.1 h.le (fun _ => w) trivial)) ()

theorem mapEnd_inv_after_unit (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u.1).mapEnd u⁻¹.1 = A := by
  rw [← mapEnd_mul, Units.inv_mul, mapEnd_one]

theorem mapEnd_unit_after_inv (u : M.endomorphismAlgebraˣ) (A : M.Sub ι) : (A.mapEnd u⁻¹.1).mapEnd u.1 = A := by
  rw [← mapEnd_mul, Units.mul_inv, mapEnd_one]

theorem mem_mapEnd_top_iff_fixed {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).mapEnd e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mapEnd_top_le_iff_left_mul {e f : M.endomorphismAlgebra} (he : e * e = e) :
    (⊤ : M.Sub Unit).mapEnd f ≤ (⊤ : M.Sub Unit).mapEnd e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_top_mul_le e f⟩
  exact (mem_mapEnd_top_iff_fixed he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem inf_mapEnd_top_eq_mul {e e' : M.endomorphismAlgebra} (he : e * e = e) (hIdempotent : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = (⊤ : M.Sub ι).mapEnd (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (mapEnd_top_mul_le e e') (h ▸ mapEnd_top_mul_le e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(mem_mapEnd_top_iff_fixed hIdempotent).1 hx.2, (mem_mapEnd_top_iff_fixed he).1 hx.1]

theorem isCompl_mapEnd_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).mapEnd e) ((⊤ : M.Sub ι).mapEnd (1 - e)) := by
  have hIdempotent : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [inf_mapEnd_top_eq_mul he hIdempotent.one_sub (by rw [mul_sub, sub_mul, mul_one, one_mul]), hIdempotent.mul_one_sub_self, mapEnd_zero]
  · simpa only [add_sub_cancel, mapEnd_one] using mapEnd_add_le e (1 - e) (⊤ : M.Sub ι)

end Sub
end SubmoduleModel

namespace ValuedSpace
open SubmoduleModel
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι : Type} [Fintype ι]

theorem length_mapEnd_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : subspaceLength (M := M) (S.mapEnd f) ≤ subspaceLength S := by
  linarith [dim_eq_endo_add_ker f S, length_nonneg (M := M) (S ⊓ Sub.comapEnd f ⊥)]

theorem length_mapEnd_sub_le (f : M.toSubmoduleModel.endomorphismAlgebra) {S T : M.Sub ι} (h : T ≤ S) :
    subspaceLength (M := M) (S.mapEnd f) - subspaceLength (M := M) (T.mapEnd f) ≤ subspaceLength S - subspaceLength T := by
  linarith [dim_eq_endo_add_ker f S, dim_eq_endo_add_ker f T, length_mono (M := M) (inf_le_inf_right (Sub.comapEnd f ⊥) h)]

theorem mapEnd_iSup {J : Sort*} (f : M.toSubmoduleModel.endomorphismAlgebra) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).mapEnd f = ⨆ j, (A j).mapEnd f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.gc_mapEnd_comapEnd f)

theorem length_sup_le (A B : M.Sub ι) : subspaceLength (A ⊔ B) ≤ subspaceLength A + subspaceLength B := by
  linarith [length_modular A B, length_nonneg (A ⊓ B)]

theorem length_add_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : subspaceLength A + subspaceLength B = M.unitLength := by
  rw [← length_modular, h.sup_eq_top, h.inf_eq_bot, dim_bot, add_zero, unitLength]

theorem le_of_eventually_le_sup_of_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => subspaceLength (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq_of_le_of_length_ge le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (subspaceLength B)) (h.mono fun n hn => ?_)
  exact (length_mono (sup_le hn le_sup_left)).trans (length_sup_le B (T n))
end ValuedSpace

end LinearSystems

end RationalAbcReading.LocalGeometry
