import RationalAbc.LocalEstimate.TraceLength
import RationalAbc.LocalEstimate.RelativeSpace
import RationalAbc.LocalEstimate.RescaleValuedSpace

/-!
# Completeness for products and endomorphisms

Project 11, readings of Alpöge–Anonymous–Claude. The first part
complements the subquotient construction in TraceSpace and the
rescaling in RescaleValuedSpace. A finite product uses the
sum of relative values and takes limits component by component.

For endomorphisms, measure the rank of f by the length of its image.
The distance between the graphs of f and g equals twice the rank of
f − g. Take a limit of Cauchy graphs in the lattice on two coordinates.
The limit has full first projection and the same length as that
projection, so every input has exactly one output. Its endomorphism
is the desired rank limit.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates

open LinearSystems.Coordinates (LatticeExpression)

-- Project 11 · P.M29268 · lines 7–13, 81–142
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Subquotients
universe u
open SubmoduleModel SubmoduleModel.Sub
variable {R : Type} [CommRing R]

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → SubmoduleModel.{u} R}
def componentOrderIso (N : J → SubmoduleModel.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (SubmoduleModel.stack N).Sub ι where
  toFun := piSub
  invFun := piComponent
  left_inv := piComponent_piSub
  right_inv := piSub_piComponent
  map_rel_iff' := piSub_le_iff
theorem component_mono {A B : (SubmoduleModel.stack N).Sub ι} (h : A ≤ B) (j : J) : piComponent A j ≤ piComponent B j :=
  (componentOrderIso N ι).symm.monotone h j
theorem component_inf (A B : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A ⊓ B) j = piComponent A j ⊓ piComponent B j :=
  congrFun ((componentOrderIso N ι).symm.map_inf A B) j
theorem component_sup (A B : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A ⊔ B) j = piComponent A j ⊔ piComponent B j :=
  congrFun ((componentOrderIso N ι).symm.map_sup A B) j
theorem component_map (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub ι) (j : J) : piComponent (A.map t) j = (piComponent A j).map t := by
  conv_lhs => rw [← piSub_piComponent A, ← piSub_map, piComponent_piSub]
theorem component_comap (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub κ) (j : J) :
    piComponent (A.comap2 t) j = (piComponent A j).comap2 t := by
  conv_lhs => rw [← piSub_piComponent A, ← piSub_comap, piComponent_piSub]
end Comp

variable [Fintype J]
theorem measured_stack (M : J → ValuedSpace.{u} R) : IsMeasuredSystem (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j) where
  relative_zero h := Finset.sum_eq_zero fun j _ => (M j).relative_zero (component_mono h j)
  rel_inf_right_eq A B := by simp only [component_inf, MeasuredSystem.rel_inf_right_eq]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (component_mono h j) (component_mono h' j)
  rel_map t A B := by simp only [component_sup, component_map, component_comap, MeasuredSystem.rel_map]

private theorem iSup_component_ne_top {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem sum_tendsto_zero {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem complete_stack (M : J → ValuedSpace.{u} R) (h) : IsStrictCompleteFinite (MeasuredSystem.ofLaws (SubmoduleModel.stack fun j => (M j).toSubmoduleModel)
    (fun A B => ∑ j, (M j).rel (piComponent A j) (piComponent B j)) h) where
  strict {_ _ A B} e := (componentOrderIso _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => piComponent (A n) j)
          (fun _ _ l => component_mono (hA l) j) (iSup_component_ne_top hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComponent_piSub, h₀]
        · exact sum_tendsto_zero fun j => by simpa only [piComponent_piSub] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => piComponent (A n) j)
          (fun _ _ l => component_mono (hA l) j) (iSup_component_ne_top hb j)
        refine ⟨piSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [piComponent_piSub, h₀]
        · exact sum_tendsto_zero fun j => by simpa only [piComponent_piSub] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => ValuedSpace.rel_ne_top _ _

end Pi

end LinearSystems.Subquotients
end

-- Project 11 · P.M07586 · lines 7–14, 19–24, 33–35, 46–53, 59–102, 107–170
section
open Filter Topology
namespace LinearSystems.Endomorphisms
universe u
open SubmoduleModel SubmoduleModel.Sub ValuedSpace

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]
theorem mapEnd_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.endomorphismAlgebra, A.mapEnd (-g) ≤ A.mapEnd g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.mapEnd g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem mapEnd_top_pow (f : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd f = ((⊤ : M.Sub Unit).mapEnd f).pow ι := by
  rw [← mapEnd_pow, pow_top]

theorem disjoint_idempotent_images {e e' : M.endomorphismAlgebra} (he : e * e = e) (hePrime : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).mapEnd (e + e') = (⊤ : M.Sub ι).mapEnd e ⊔ (⊤ : M.Sub ι).mapEnd e' ∧
      (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = ⊥ := by
  refine ⟨le_antisymm (mapEnd_add_le e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_bot2.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using mapEnd_top_mul_le (ι := ι) (e + e') e
  · simpa only [add_mul, hePrime, h, zero_add] using mapEnd_top_mul_le (ι := ι) (e + e') e'
  · exact (idempotent_fixes_image he hx.1 i).symm.trans (zero_on_image_of_mul_eq_zero h hx.2 i)

theorem graph_of_total_single_valued (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have hPair : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact hPair ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem firstProjection_graph (f : M.endomorphismAlgebra) : (endGraph f).map (selectionMatrix R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => mem_map_reindex.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_endGraph.2 rfl, rfl⟩

theorem firstProjection_graph_inter_graph (f g : M.endomorphismAlgebra) :
    (endGraph f ⊓ endGraph g).map (selectionMatrix R Sum.inl) = (⊥ : M.Sub Unit).comapEnd (f - g) := by
  refine Sub.ext fun y => mem_map_reindex.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_bot2.2 (funext fun _ => sub_eq_zero.2 ((mem_endGraph.1 hx.1).symm.trans (mem_endGraph.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_endGraph.2 rfl, mem_endGraph.2
      (sub_eq_zero.1 (congrFun (mem_bot2.1 (mem_comapEnd.1 hy)) ()))⟩, rfl⟩
end Elements

section Lengths
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι : Type} [Fintype ι]

theorem length_sup_le_add (A B : M.Sub ι) : subspaceLength (A ⊔ B) ≤ subspaceLength A + subspaceLength B := by
  linarith [length_modular A B, length_nonneg (A ⊓ B)]

theorem length_image_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : subspaceLength (M := M) (S.mapEnd f) ≤ subspaceLength S := by
  linarith [dim_eq_endo_add_ker f S, length_nonneg (M := M) (S ⊓ comapEnd f ⊥)]

theorem graph_of_full_lengths (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : subspaceLength (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.unitLength)
    (h₂ : subspaceLength Γ = M.unitLength) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have hFullProjection : (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = ⊤ := CompleteValuedLattice.eq_top_of_total_le (L := M.Sub Unit) h₁.ge
  have split := length_eq_map_add_kernel (selectionMatrix R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CompleteValuedLattice.eq_bot_of_val_nonpos (L := M.Sub (Unit ⊕ Unit)) (by rw [val_eq_dim]; linarith)
  refine graph_of_total_single_valued Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := mem_map_reindex.1 (hFullProjection.ge (mem_top2 fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_bot2.1 (ker.le ⟨hx, mem_comap_reindex.2 (mem_bot2.2 (funext fun _ => h))⟩)) _

theorem length_firstProjection_of_le_graph {f : M.toSubmoduleModel.endomorphismAlgebra} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ endGraph f) :
    subspaceLength (G.map (selectionMatrix R Sum.inl) : M.Sub Unit) = subspaceLength G := by
  have ker : G ⊓ Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_bot2.1 (mem_comap_reindex.1 hx.2)) ()
    refine mem_bot2.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_endGraph.1 (h hx.1), fst, map_zero]; rfl)
  rw [length_eq_map_add_kernel (selectionMatrix R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, dim_bot, add_zero]

theorem length_graph (f : M.toSubmoduleModel.endomorphismAlgebra) : subspaceLength (M := M) (endGraph f) = M.unitLength := by
  rw [← length_firstProjection_of_le_graph le_rfl, firstProjection_graph, ValuedSpace.unitLength]

theorem distance_graphs (f g : M.toSubmoduleModel.endomorphismAlgebra) : ValuedLattice.latticeDistance (L := M.Sub (Unit ⊕ Unit)) (endGraph f) (endGraph g) =
    2 * subspaceLength ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have meet := length_firstProjection_of_le_graph (M := M) (inf_le_left : endGraph f ⊓ endGraph g ≤ endGraph f)
  have hModular := length_modular (M := M) (endGraph f) (endGraph g)
  have rank := dim_eq_endo_add_ker (f - g) (⊤ : M.Sub Unit)
  rw [firstProjection_graph_inter_graph] at meet
  rw [length_graph, length_graph, ValuedSpace.unitLength] at hModular
  rw [top_inf_eq] at rank
  rw [ValuedLattice.latticeDistance, val_eq_dim, val_eq_dim]
  linarith

theorem relative_image_bound (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : ValuedLattice.rel (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤
    Fintype.card ι * subspaceLength ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have le : S.mapEnd f ≤ S.mapEnd g ⊔ (⊤ : M.Sub ι).mapEnd (f - g) := by
    have := mapEnd_add_le g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (mapEnd_mono _ le_top) _)
  have := (length_mono (M := M) (sup_le le le_sup_left)).trans (length_sup_le_add _ _)
  rw [mapEnd_top_pow, length_pow] at this
  rw [ValuedLattice.rel_eq_val_sup_sub, val_eq_dim, val_eq_dim]
  linarith

theorem exists_limit_in_rank (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, subspaceLength (Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun n => subspaceLength (Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := ValuedLattice.exists_limit_of_cauchy (L := M.Sub (Unit ⊕ Unit)) (fun n => endGraph (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [distance_graphs (f m) (f n), hN m hm n hn]
  have length : subspaceLength Γ = M.unitLength := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [val_eq_dim, length_graph] using ValuedLattice.abs_val_sub_le_valDist (L := M.Sub _) (endGraph (f n)) Γ
  have hFullProjection : subspaceLength (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.unitLength := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (latticeDistance_map_le (selectionMatrix R Sum.inl) _ Γ))).symm
    rw [firstProjection_graph]
    exact ValuedLattice.abs_val_sub_le_valDist (L := M.Sub Unit) ⊤ (Γ.map (selectionMatrix R Sum.inl))
  obtain ⟨g, hg⟩ := graph_of_full_lengths Γ hFullProjection length
  obtain rfl : Γ = endGraph g := Sub.ext fun x => (hg x).trans mem_endGraph.symm
  simp only [distance_graphs] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end Lengths

end LinearSystems.Endomorphisms
end

end RationalAbcReading.LocalGeometry
