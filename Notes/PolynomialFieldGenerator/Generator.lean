import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Polynomial.GaussLemma
import Notes.PolynomialDifferenceDivisibility.Degree

/-!
Adjoin two polynomials in the parameter to the base field. A nonconstant
coefficient of the lifted minimal polynomial of the parameter generates
the same intermediate field. The key degree comparison comes from
difference divisibility, not from an extra field-theoretic hypothesis.
-/

set_option autoImplicit false

noncomputable section

open Polynomial
open scoped Polynomial

namespace PolynomialFieldGenerator

variable {K : Type*} [Field K]

-- Project 07 · P.M32942 · lines 20–21

abbrev polynomialPairField (p q : K[X]) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K (Set.range fun i => algebraMap K[X] (RatFunc K) (![p, q] i))

private theorem nonconstantImageNotScalar {u : K[X]} (nonconstant : 0 < u.natDegree) :
    algebraMap K[X] (RatFunc K) u ∉ (⊥ : IntermediateField K (RatFunc K)) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨a, valueEq⟩
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)] at valueEq
  have polynomialEq := IsFractionRing.injective K[X] (RatFunc K) valueEq
  rw [← polynomialEq, Polynomial.algebraMap_eq, natDegree_C] at nonconstant
  exact lt_irrefl 0 nonconstant

private theorem parameterIntegral
    {E : IntermediateField K (RatFunc K)} {u : K[X]}
    (nonconstant : 0 < u.natDegree) (belongs : algebraMap K[X] (RatFunc K) u ∈ E) :
    IsIntegral E (RatFunc.X : RatFunc K) := by
  have notScalarField : E ≠ ⊥ := fun h => nonconstantImageNotScalar nonconstant (h ▸ belongs)
  exact (RatFunc.IntermediateField.isAlgebraic_X notScalarField).isIntegral

private def differenceInField {E : IntermediateField K (RatFunc K)} (u : K[X])
    (belongs : algebraMap K[X] (RatFunc K) u ∈ E) : E[X] :=
  u.map (algebraMap K E) - C ⟨_, belongs⟩

private theorem differenceVanishesAtParameter {E : IntermediateField K (RatFunc K)}
    (u : K[X]) (belongs : algebraMap K[X] (RatFunc K) u ∈ E) :
    aeval (RatFunc.X : RatFunc K) (differenceInField u belongs) = 0 := by
  simp [differenceInField, Polynomial.aeval_map_algebraMap]

/-- Over the ambient rational function field the two presentations of the difference agree. -/
private theorem differenceMapsAgree {E : IntermediateField K (RatFunc K)}
    (u : K[X]) (belongs : algebraMap K[X] (RatFunc K) u ∈ E) :
    (differenceInField u belongs).map (algebraMap E (RatFunc K)) =
      (u.map C - C u).map (algebraMap K[X] (RatFunc K)) := by
  simp only [differenceInField, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
  congr 1

-- Project 07 · P.M32942 · lines 45–81 · adapted

/-- A nonconstant polynomial in the field gives a monic polynomial-coefficient lift of the minimal polynomial. -/
theorem liftMinimalPolynomial {E : IntermediateField K (RatFunc K)} {u : K[X]}
    (nonconstant : 0 < u.natDegree) (belongs : algebraMap K[X] (RatFunc K) u ∈ E) :
    ∃ Φ : K[X][X], Φ.map (algebraMap K[X] (RatFunc K)) =
      (minpoly E (RatFunc.X : RatFunc K)).map (algebraMap E (RatFunc K)) := by
  have integralParameter := parameterIntegral nonconstant belongs
  let normalizedAtE : E[X] :=
    C (algebraMap K E u.leadingCoeff⁻¹) * differenceInField u belongs
  have vanishes : aeval (RatFunc.X : RatFunc K) normalizedAtE = 0 := by
    simp [normalizedAtE, differenceVanishesAtParameter]
  have minimalDivides : minpoly E (RatFunc.X : RatFunc K) ∣ normalizedAtE :=
    minpoly.dvd E _ vanishes
  let normalizedOverPolynomialRing : K[X][X] :=
    C (C u.leadingCoeff⁻¹) * (u.map C - C u)
  have leadingOfDifference : (u.map C - C u).leadingCoeff = C u.leadingCoeff := by
    rw [leadingCoeff, PolynomialDifferenceDivisibility.degreeOfDifference, coeff_sub,
      coeff_C_of_ne_zero (Nat.ne_of_gt nonconstant), sub_zero, coeff_map]
    rfl
  have monicNormalization : normalizedOverPolynomialRing.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingOfDifference, ← C_mul, inv_mul_cancel₀
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt nonconstant)), C_1]
  have normalizedMapsAgree :
      normalizedAtE.map (algebraMap E (RatFunc K)) =
        normalizedOverPolynomialRing.map (algebraMap K[X] (RatFunc K)) := by
    simp only [normalizedAtE, normalizedOverPolynomialRing, Polynomial.map_mul, Polynomial.map_C]
    rw [differenceMapsAgree u belongs]
    congr 2
  have mappedDivides :
      (minpoly E (RatFunc.X : RatFunc K)).map (algebraMap E (RatFunc K)) ∣
        normalizedOverPolynomialRing.map (algebraMap K[X] (RatFunc K)) :=
    normalizedMapsAgree ▸ Polynomial.map_dvd _ minimalDivides
  obtain ⟨lifted, liftedTimesLeading⟩ :=
    IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) monicNormalization mappedDivides
  -- The mapped minimal polynomial is monic, so its leading scalar is one.
  refine ⟨lifted, ?_⟩
  rw [← liftedTimesLeading, ((minpoly.monic integralParameter).map _).leadingCoeff, C_1, mul_one]

private theorem someLiftedCoefficientNonconstant {E : IntermediateField K (RatFunc K)}
    {Φ : K[X][X]} (monic : Φ.Monic)
    (lift : Φ.map (algebraMap K[X] (RatFunc K)) =
      (minpoly E (RatFunc.X : RatFunc K)).map (algebraMap E (RatFunc K))) :
    ∃ i, 0 < (Φ.coeff i).natDegree := by
  by_contra! allConstant
  -- If every coefficient were constant, this would be a relation over K.
  let overBase : K[X] := Φ.map constantCoeff
  have remap : overBase.map C = Φ := by
    ext1 n
    rw [coeff_map, show overBase = Φ.map constantCoeff from rfl, coeff_map, constantCoeff_apply]
    exact (eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (allConstant n))).symm
  have relationNonzero : overBase ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at remap
    exact monic.ne_zero remap.symm
  apply RatFunc.transcendental_X (K := K)
  refine ⟨overBase, relationNonzero, ?_⟩
  have sourceRelation := minpoly.aeval E (RatFunc.X : RatFunc K)
  rw [← Polynomial.eval_map_algebraMap, ← lift, ← remap, Polynomial.map_map,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
    Polynomial.eval_map_algebraMap] at sourceRelation
  exact sourceRelation

-- Project 07 · P.M32942 · lines 83–150 · adapted

/-- A pair of polynomials, not both constant, generates the field of a single polynomial. -/
theorem existsPolynomialGenerator {p q : K[X]}
    (oneNonconstant : 0 < p.natDegree ∨ 0 < q.natDegree) :
    ∃ c : K[X], 0 < c.natDegree ∧
      polynomialPairField p q = IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c} := by
  let E := polynomialPairField p q
  obtain ⟨u, uNonconstant, uInE⟩ :
      ∃ u : K[X], 0 < u.natDegree ∧ algebraMap K[X] (RatFunc K) u ∈ E := by
    rcases oneNonconstant with hp | hq
    · exact ⟨p, hp, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩
    · exact ⟨q, hq, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩
  have integralParameter := parameterIntegral uNonconstant uInE
  have inclusionInjective : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective _ _
  obtain ⟨Φ, lift⟩ := liftMinimalPolynomial uNonconstant uInE
  have monicΦ : Φ.Monic :=
    monic_of_injective inclusionInjective (lift ▸ (minpoly.monic integralParameter).map _)
  obtain ⟨i, coefficientNonconstant⟩ := someLiftedCoefficientNonconstant monicΦ lift
  let c := Φ.coeff i
  have chosenCoefficient :
      algebraMap K[X] (RatFunc K) c =
        algebraMap E (RatFunc K) ((minpoly E (RatFunc.X : RatFunc K)).coeff i) := by
    simpa only [c, coeff_map] using congrArg (fun p : (RatFunc K)[X] => p.coeff i) lift
  have cInE : algebraMap K[X] (RatFunc K) c ∈ E := by
    rw [chosenCoefficient]
    exact SetLike.coe_mem _
  -- Minimality gives divisibility after mapping, and monicity descends it.
  have dividesDifference : Φ ∣ c.map C - C c := by
    apply (Polynomial.map_dvd_map (algebraMap K[X] (RatFunc K)) inclusionInjective monicΦ).mp
    rw [lift, ← differenceMapsAgree c cInE]
    exact Polynomial.map_dvd _ (minpoly.dvd E _ (differenceVanishesAtParameter c cInE))
  have degreeBound : c.natDegree ≤ Φ.natDegree :=
    PolynomialDifferenceDivisibility.coefficientDegreeLe rfl coefficientNonconstant dividesDifference
  let byCoefficient := IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c}
  have retainedInside : byCoefficient ≤ E := IntermediateField.adjoin_simple_le_iff.mpr cInE
  have degreeOverE : Φ.natDegree = Module.finrank E (RatFunc K) := by
    rw [← natDegree_map_eq_of_injective inclusionInjective, lift,
      natDegree_map_eq_of_injective (algebraMap E (RatFunc K)).injective,
      ← (RatFunc.IntermediateField.adjoinXEquiv E).toLinearEquiv.finrank_eq,
      IntermediateField.adjoin.finrank integralParameter]
  have degreeOverCoefficient : Module.finrank byCoefficient (RatFunc K) = c.natDegree := by
    change Module.finrank (IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c})
      (RatFunc K) = c.natDegree
    rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      natDegree_one, max_eq_left (Nat.zero_le _)]
  have : FiniteDimensional byCoefficient (RatFunc K) :=
    Module.finite_of_finrank_pos (degreeOverCoefficient.symm ▸ coefficientNonconstant)
  -- A smaller intermediate field cannot give a smaller extension degree.
  have equalFields : byCoefficient = E :=
    IntermediateField.eq_of_le_of_finrank_le' retainedInside (by
      calc
        Module.finrank byCoefficient (RatFunc K) = c.natDegree := degreeOverCoefficient
        _ ≤ Φ.natDegree := degreeBound
        _ = Module.finrank E (RatFunc K) := degreeOverE)
  exact ⟨c, coefficientNonconstant, equalFields.symm⟩

end PolynomialFieldGenerator
