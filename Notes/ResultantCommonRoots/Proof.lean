module

public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

/-!
Project 05 · P.M57682:14–86 (adapted).

After specializing the other variables, the first polynomial is still
monic of degree m. The resultant is therefore the product of values of
the second polynomial at the roots of the first.
-/

namespace ResultantCommonRootsTeaching

open MvPolynomial
open ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

-- Project 05 · P.M57682 · lines 14–27 · w160739 · adapted
/-- Specializing the other variables and then evaluating the first variable is
the same as evaluating the original form at the combined point. -/
theorem evalSpecializedFirstVariable {K L : Type} [Field K] [Field L] [Algebra K L] {q : ℕ}
    (f : MvPolynomial (Fin (q + 1)) K) (t : Fin q → L) (x : L) :
    ((finSuccEquiv K q f).map (aeval t).toRingHom).eval x = aeval (Fin.cons x t) f := by
  let evalAfterSplitting : Polynomial (MvPolynomial (Fin q) K) →ₐ[K] L :=
    Polynomial.eval₂AlgHom (aeval t) x (fun _ => Commute.all _ _)
  have sameOnGenerators : evalAfterSplitting.comp (finSuccEquiv K q).toAlgHom =
      aeval (Fin.cons x t) := by
    apply MvPolynomial.algHom_ext
    intro i
    change evalAfterSplitting (finSuccEquiv K q (X i)) = aeval (Fin.cons x t) (X i)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [finSuccEquiv_X_zero, aeval_X, Fin.cons_zero]
      change Polynomial.eval₂ (aeval t).toRingHom x Polynomial.X = x
      exact Polynomial.eval₂_X _ _
    · rw [finSuccEquiv_X_succ, aeval_X, Fin.cons_succ]
      change Polynomial.eval₂ (aeval t).toRingHom x (Polynomial.C (X j)) = t j
      rw [Polynomial.eval₂_C]
      exact MvPolynomial.aeval_X t j
  rw [Polynomial.eval_map]
  exact DFunLike.congr_fun sameOnGenerators f

-- Project 05 · P.M57682 · lines 29–34 · w310517 · adapted
/-- A form of total homogeneous degree m has first-variable degree at most m. -/
theorem firstVariableDegreeLe {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (homogeneous : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree f 0).trans homogeneous.totalDegree_le

-- Project 05 · P.M57682 · lines 36–54 · w848023 · adapted
/-- The coefficient of the highest allowed power is homogeneous of degree
zero, hence is the constant given by the pure first-variable term. -/
theorem topFirstVariableCoefficientIsOne {K : Type} [Field K] {q m : ℕ}
    {f : MvPolynomial (Fin (q + 1)) K}
    (homogeneous : f.IsHomogeneous m) (pureCoefficient : f.coeff (Finsupp.single 0 m) = 1) :
    (finSuccEquiv K q f).coeff m = 1 := by
  let a := (finSuccEquiv K q f).coeff m
  have degreeZero : a.totalDegree = 0 := by
    rw [totalDegree_zero_iff_isHomogeneous]
    exact homogeneous.finSuccEquiv_coeff_isHomogeneous m 0 (Nat.add_zero _)
  have constantValue : a.coeff 0 = 1 := by
    change ((finSuccEquiv K q f).coeff m).coeff 0 = 1
    rw [finSuccEquiv_coeff_coeff, Finsupp.cons_zero_eq_single_zero, pureCoefficient]
  calc
    a = C (a.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp degreeZero
    _ = 1 := by rw [constantValue, map_one]

-- Project 05 · P.M57682 · lines 59–86 · w487718 · adapted
/-- A zero of the resultant lifts to a common zero over the algebraically closed
target, with the original first-form normalization and degree-slot bounds. -/
theorem liftResultantZeroToCommonRoot : ResultantCommonRootLifting := by
  intro K L _ _ _ _ q m f g _positiveDegree homogeneousF pureCoefficient homogeneousG t resultantZero
  let φ : MvPolynomial (Fin q) K →+* L := (aeval t).toRingHom
  let F : Polynomial L := (finSuccEquiv K q f).map φ
  let G : Polynomial L := (finSuccEquiv K q g).map φ

  -- Specialization cannot increase the degree and sends the top coefficient 1 to 1.
  have topPreserved : F.coeff m = 1 := by
    change ((finSuccEquiv K q f).map φ).coeff m = 1
    rw [Polynomial.coeff_map, topFirstVariableCoefficientIsOne homogeneousF pureCoefficient, map_one]
  have FdegreeLe : F.natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans (firstVariableDegreeLe homogeneousF)
  have Fdegree : F.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero FdegreeLe (topPreserved ▸ one_ne_zero)
  have Fmonic : F.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one m FdegreeLe topPreserved
  have GdegreeLe : G.natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans (firstVariableDegreeLe homogeneousG)

  have resultantAsProduct :
      aeval t (firstVariableResultant m f g) = (F.roots.map G.eval).prod := by
    calc
      aeval t (firstVariableResultant m f g) = F.resultant G m m := by
        change φ ((finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m) = F.resultant G m m
        rw [Polynomial.resultant_map_map]
      _ = (F.roots.map G.eval).prod := by
        simpa only [Fdegree, Fmonic.leadingCoeff, one_pow, one_mul] using
          Polynomial.resultant_eq_prod_eval F G m GdegreeLe (IsAlgClosed.splits F)

  have productZero : (F.roots.map G.eval).prod = 0 :=
    resultantAsProduct.symm.trans resultantZero
  obtain ⟨x, rootOfF, zeroOfG⟩ :=
    Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp productZero)
  have zeroOfF : F.eval x = 0 := (Polynomial.mem_roots Fmonic.ne_zero).mp rootOfF
  exact ⟨x, (evalSpecializedFirstVariable f t x).symm.trans zeroOfF,
    (evalSpecializedFirstVariable g t x).symm.trans zeroOfG⟩

end ResultantCommonRootsTeaching
