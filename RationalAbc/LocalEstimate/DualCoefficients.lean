import RationalAbc.LocalEstimate.DualDimensions

/-!
# Coefficient functionals and the exact kernel

Project 11, P.M30009. Reading of Alpöge–Anonymous–Claude.
Every functional on the truncated space is a finite sum of coefficient
functionals. Restricting the support to U makes its annihilator the span
of the functionals indexed outside U.

For the kernel test, assume the low dual weights map onto the target
and the high ones map to zero. The low-weight space has the same dimension
as the target, so its restriction is injective. Splitting any polynomial
into low and high parts gives the reverse kernel inclusion.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.DualConstruction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def coeffFunctional (I : WittMultiIndex dep) : TruncatedDual p dep K N := (lcoeff K I).comp (truncatedSpace p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeffFunctional_apply (I : WittMultiIndex dep) (Q : truncatedSpace p dep K N) : coeffFunctional p K N I Q = (Q : CoordPolynomial K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_truncatedAnnihilator {M : Submodule K (CoordPolynomial K dep)} {φ : TruncatedDual p dep K N} :
    φ ∈ truncatedAnnihilator p dep K N M ↔ ∀ Q : truncatedSpace p dep K N, (Q : CoordPolynomial K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_truncatedSpace {I : WittMultiIndex dep} (hI : indexWeight p 1 I < N) : (monomial I 1 : CoordPolynomial K dep) ∈ truncatedSpace p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem finite_strict_indices (N : ℝ) : {I : WittMultiIndex dep | indexWeight p 1 I < N}.Finite :=
  (finite_bounded_indices (p := p) N).subset fun a (h : indexWeight p 1 a < N) => (h.le : indexWeight p 1 a ≤ N)

omit [DecidableEq ι] in
theorem expand_dual (φ : TruncatedDual p dep K N) :
    φ = ∑ I ∈ (finite_strict_indices (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_truncatedSpace ((finite_strict_indices N).mem_toFinset.1 I.2)⟩ • coeffFunctional p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (finite_strict_indices (p := p) (dep := dep) N).toFinset.attach,
      (Q : CoordPolynomial K dep).coeff I.1 • (⟨monomial I.1 1, monomial_mem_truncatedSpace ((finite_strict_indices N).mem_toFinset.1 I.2)⟩ :
        truncatedSpace p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : CoordPolynomial K dep).coeff I) : CoordPolynomial K dep)]
    conv_lhs => rw [(Q : CoordPolynomial K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_weightBelow_iff.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coeffFunctional_apply, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem annihilator_restrictSupport (U : Set (WittMultiIndex dep)) :
    truncatedAnnihilator p dep K N (restrictSupport K U) = Submodule.span K (coeffFunctional p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [expand_dual φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [mem_truncatedAnnihilator.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine mem_truncatedAnnihilator.2 fun Q hQ => ?_
    rw [coeffFunctional_apply]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightBelow : truncatedAnnihilator p dep K N (weightBelow p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => mem_truncatedAnnihilator.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightAtLeast : truncatedAnnihilator p dep K N (weightAtLeast p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine mem_truncatedAnnihilator.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_weightBelow_iff.1 Q.2 a ha) (not_lt.2 (mem_weightAtLeast_iff.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem map_annihilator {u u' : Module.End K (truncatedSpace p dep K N)} {g : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep}
    (hu : ∀ Q, (u Q : CoordPolynomial K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (CoordPolynomial K dep)) :
    (truncatedAnnihilator p dep K N M).map u.dualMap = truncatedAnnihilator p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine mem_truncatedAnnihilator.2 fun Q hQ => mem_truncatedAnnihilator.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, mem_truncatedAnnihilator.2 fun Q hQ => mem_truncatedAnnihilator.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def reversedDegree (p : ℕ) (a : WittMultiIndex dep) : ι → ℕ := slotDegree p (a.mapDomain reverseLevel)

variable (p dep) in
def degreeWeight (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem indexWeight_eq_degreeWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : indexWeight p ω a = degreeWeight p dep ω (slotDegree p a) := indexWeight_eq_sum ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_reverse_twice (a : WittMultiIndex dep) : (a.mapDomain (reverseLevel (dep := dep))).mapDomain reverseLevel = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (reverseLevel ∘ reverseLevel : Coordinate dep → Coordinate dep) = id := funext reverseLevel_involutive
  rw [this, Finsupp.mapDomain_id]

theorem dualWeight_eq_degreeWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : dualIndexWeight p ω a = degreeWeight p dep ω (reversedDegree p a) := by
  rw [reversedDegree, ← indexWeight_eq_degreeWeight, ← dualWeight_reverseLevel, mapDomain_reverse_twice]

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_single (v : Coordinate dep) (s : ℕ) : slotDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [slotDegree, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedDegree_add (a b : WittMultiIndex dep) : reversedDegree p (a + b) = reversedDegree p a + reversedDegree p b := by
  rw [reversedDegree, Finsupp.mapDomain_add, slotDegree_add, reversedDegree, reversedDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedDegree_zero : reversedDegree p (0 : WittMultiIndex dep) = 0 := by
  rw [reversedDegree, Finsupp.mapDomain_zero, slotDegree_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedDegree_single (v : Coordinate dep) (s : ℕ) :
    reversedDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (reverseLevel v).1.2 * s) := by
  rw [reversedDegree, Finsupp.mapDomain_single, slotDegree_single]
  rfl

omit [DecidableEq ι] in
theorem finite_dual_indices (N : ℝ) : {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.Finite := by
  refine ((finite_strict_indices (p := p) (dep := dep) N).image (Finsupp.mapDomain reverseLevel)).subset fun a ha => ?_
  refine ⟨a.mapDomain reverseLevel, ?_, mapDomain_reverse_twice a⟩
  rwa [Set.mem_ofPred_eq, ← dualWeight_reverseLevel, mapDomain_reverse_twice]

omit [DecidableEq ι] in
theorem finite_dualWeightBelow (N : ℝ) : Module.Finite K (dualWeightLT p dep K 1 N) :=
  have := (finite_dual_indices (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_dualWeightBelow (N : ℝ) : Module.finrank K (dualWeightLT p dep K 1 N) = Module.finrank K (TruncatedDual p dep K N) := by
  rw [finrank_truncatedDual]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem ker_of_dual_images (π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N) (hlt : (dualWeightLT p dep K 1 N).map π = ⊤)
    (hHigh : (dualWeightGE p dep K 1 N).map π = ⊥) : LinearMap.ker π = dualWeightGE p dep K 1 N := by
  classical
  have hle : dualWeightGE p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hHigh
  refine le_antisymm (fun φ hφ => ?_) hle
  have := finite_dualWeightBelow (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (dualWeightLT p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_dualWeightBelow N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : dualWeightLT p dep K 1 N ⊔ dualWeightGE p dep K 1 N = ⊤ := by
    rw [dualWeightLT, dualWeightGE, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : dualWeightLT p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end LinearSystems.Coordinates.WittCoordinates.DualConstruction

end RationalAbcReading.LocalGeometry
