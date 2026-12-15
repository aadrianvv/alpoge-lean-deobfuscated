import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
Project 04, P.M40572:8–70. Restrict a complex point to a finite set of
generators, avoid finitely many coincidences along an affine line, then
remove powers of X from an annihilating polynomial. These are three
inputs to the later complex point approximation, not the approximation
theorem itself.
-/

namespace FiniteIntegralFibresTeaching

open Polynomial

/-- An extension is determined by finitely many generator values,
each in the root set of a monic polynomial. -/
theorem finiteFibreByGeneratorRoots (k R A : Type*) [Field k] [CommRing R] [CommRing A]
    [Algebra k ℂ] [Algebra k A] [Algebra R A] [Algebra.FiniteType k A]
    [Algebra.IsIntegral R A] (φ : R →+* ℂ) :
    {w : A →ₐ[k] ℂ | (w : A →+* ℂ).comp (algebraMap R A) = φ}.Finite := by
  classical
  obtain ⟨generators, generate⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  choose polynomials monic annihilates using
    fun i : generators => Algebra.IsIntegral.isIntegral (R := R) (i : A)
  let extensions : Set (A →ₐ[k] ℂ) := {w | (w : A →+* ℂ).comp (algebraMap R A) = φ}
  let roots (i : generators) := ((polynomials i).map φ).roots.toFinset
  have allowed (point : extensions) (i : generators) : point.1 i ∈ roots i := by
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((monic i).map φ).ne_zero).mpr ?_)
    change ((polynomials i).map φ).eval (point.1 i) = 0
    rw [Polynomial.eval_map]
    have agrees : (point.1 : A →+* ℂ).comp (algebraMap R A) = φ := point.2
    have transport := Polynomial.hom_eval₂ (polynomials i) (algebraMap R A)
      (point.1 : A →+* ℂ) (i : A)
    rw [agrees, annihilates i, map_zero] at transport
    exact transport.symm
  let encode (point : extensions) (i : generators) : ↑(roots i) :=
    ⟨point.1 i, allowed point i⟩
  have injective : Function.Injective encode := by
    intro x y same
    apply Subtype.ext
    apply AlgHom.ext_of_adjoin_eq_top generate
    intro i hi
    exact congrArg Subtype.val (congrFun same ⟨i, hi⟩)
  exact Set.finite_coe_iff.mp (Finite.of_injective encode injective)

/-- When a new rival is added, move along a line on which that rival and
the chosen point have different slopes. Any old rival either never
coincides with the chosen point or forbids a single scalar. -/
theorem separatingElementByAffineLine (k A : Type*) [Field k] [Infinite k] [CommRing A]
    [Algebra k A] [Algebra k ℂ] (z : A →ₐ[k] ℂ) {F : Set (A →ₐ[k] ℂ)}
    (hF : F.Finite) : ∃ u : A, ∀ w ∈ F, w ≠ z → w u ≠ z u := by
  classical
  have separate (rivals : Finset (A →ₐ[k] ℂ)) :
      z ∉ rivals → ∃ u : A, ∀ w ∈ rivals, w u ≠ z u := by
    induction rivals using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp⟩
    | @insert pivot others _ ih =>
      intro avoids
      have pivotNe : pivot ≠ z := by
        intro same
        exact avoids (Finset.mem_insert.mpr (.inl same.symm))
      obtain ⟨base, baseWorks⟩ := ih (fun hz => avoids (Finset.mem_insert_of_mem hz))
      have witness : ∃ direction : A, pivot direction ≠ z direction := by
        by_contra absent
        exact pivotNe (AlgHom.ext fun v => by
          by_contra equal
          exact absent ⟨v, equal⟩)
      obtain ⟨direction, differentSlopes⟩ := witness
      let line (t : k) : A := base + t • direction
      have gap (w : A →ₐ[k] ℂ) (t : k) :
          w (line t) - z (line t) =
            (w base - z base) + (algebraMap k ℂ t) * (w direction - z direction) := by
        simp only [line, map_add, Algebra.smul_def, map_mul, AlgHom.commutes]
        ring
      let coincidence (w : A →ₐ[k] ℂ) : Set k := {t | w (line t) = z (line t)}
      have finiteCoincidence (w : A →ₐ[k] ℂ) (hw : w ∈ insert pivot others) :
          (coincidence w).Finite := by
        by_cases flat : w direction = z direction
        · have notPivot : w ≠ pivot := by
            intro eq
            exact differentSlopes (eq ▸ flat)
          have oldRival := (Finset.mem_insert.mp hw).resolve_left notPivot
          refine Set.finite_empty.subset fun t ht => ?_
          have zeroGap := (gap w t).symm.trans (sub_eq_zero.mpr ht)
          rw [flat, sub_self, mul_zero, add_zero] at zeroGap
          exact (baseWorks w oldRival (sub_eq_zero.mp zeroGap)).elim
        · refine Set.Subsingleton.finite ?_
          intro t ht t' ht'
          have first := (gap w t).symm.trans (sub_eq_zero.mpr ht)
          have second := (gap w t').symm.trans (sub_eq_zero.mpr ht')
          apply (algebraMap k ℂ).injective
          apply mul_right_cancel₀ (sub_ne_zero.mpr flat)
          exact add_left_cancel (first.trans second.symm)
      let excluded : Set k := ⋃ w ∈ (↑(insert pivot others) : Set (A →ₐ[k] ℂ)), coincidence w
      have finiteExcluded : excluded.Finite :=
        (Finset.finite_toSet _).biUnion fun w hw => finiteCoincidence w hw
      obtain ⟨t, outside⟩ := finiteExcluded.exists_notMem
      refine ⟨line t, fun w hw hit => outside ?_⟩
      exact Set.mem_iUnion₂.2 ⟨w, hw, hit⟩
  obtain ⟨u, works⟩ := separate (hF.toFinset.erase z) (by simp)
  exact ⟨u, fun w hw ne => works w (Finset.mem_erase.mpr ⟨ne, hF.mem_toFinset.mpr hw⟩)⟩

/-- Cancel the factor X in an annihilating polynomial whenever the constant
term vanishes. The evaluated factor is nonzero, so the shorter polynomial
still annihilates the same element. -/
private theorem removeZeroConstantFactors {R A : Type*} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] {x : A} (nonzero : x ≠ 0) :
    ∀ degree : ℕ, ∀ p : R[X], p.natDegree = degree → p.Monic → Polynomial.aeval x p = 0 →
      ∃ q : R[X], Polynomial.aeval x q = 0 ∧ q.coeff 0 ≠ 0 := by
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  intro degree
  induction degree using Nat.strong_induction_on with
  | h degree previous =>
    intro p degreeEq monic root
    by_cases constantZero : p.coeff 0 = 0
    · obtain ⟨q, shape⟩ := Polynomial.X_dvd_iff.mpr constantZero
      have factorMonic : q.Monic := Polynomial.monic_X.of_mul_monic_left (shape ▸ monic)
      have productZero : x * Polynomial.aeval x q = 0 := by
        simpa only [shape, map_mul, Polynomial.aeval_X] using root
      have smaller : q.natDegree < degree := by
        rw [← degreeEq, shape, Polynomial.monic_X.natDegree_mul factorMonic, Polynomial.natDegree_X]
        omega
      exact previous q.natDegree smaller q rfl factorMonic
        ((mul_eq_zero.mp productZero).resolve_left nonzero)
    · exact ⟨p, root, constantZero⟩

/-- The nonzero constant term of a shortened annihilator is a base
element divisible by the given element after applying the algebra map. -/
theorem nonzeroBaseMultipleByCancelling {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {h : A} (nonzero : h ≠ 0) (integral : IsIntegral R h) :
    ∃ N : R, N ≠ 0 ∧ h ∣ algebraMap R A N := by
  obtain ⟨p, monic, vanishes⟩ := integral
  obtain ⟨q, root, constantNe⟩ :=
    removeZeroConstantFactors nonzero p.natDegree p rfl monic
      (by simpa only [Polynomial.aeval_def] using vanishes)
  have noConstant : (q - Polynomial.C (q.coeff 0)).coeff 0 = 0 := by
    simp [Polynomial.coeff_sub]
  obtain ⟨remainder, shape⟩ := Polynomial.X_dvd_iff.mpr noConstant
  have product : h * Polynomial.aeval h remainder = -(algebraMap R A (q.coeff 0)) := by
    have evaluated := congrArg (Polynomial.aeval h) shape
    simpa only [map_sub, Polynomial.aeval_C, root, zero_sub, map_mul, Polynomial.aeval_X]
      using evaluated.symm
  refine ⟨q.coeff 0, constantNe, -Polynomial.aeval h remainder, ?_⟩
  rw [mul_neg, product, neg_neg]

end FiniteIntegralFibresTeaching
