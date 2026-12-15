module

public import P.Consequences.F.FrickeSeriesAndCoefficientSubgroups
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

/-!
Project 04, P.M35728:23–59 (adapted). In the quotient by the prime
integer ℓ, both the restricted automorphism and ℓth powering give ring
maps, and they agree on the generator of the cyclotomic integer ring.
-/

namespace CyclotomicFrobeniusCongruenceTeaching

open ArithmeticResults

-- Project 04 · P.M35728 · lines 11–18, 37–43 · adapted
/-- The extra binomial term vanishes in a ring where the prime is zero. -/
private def primePowerRingHom (R : Type*) [CommSemiring R] {ℓ : ℕ}
    (prime : ℓ.Prime) (primeZero : (ℓ : R) = 0) : R →+* R where
  toFun x := x ^ ℓ
  map_zero' := zero_pow prime.ne_zero
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_add' x y := by
    obtain ⟨error, addPow⟩ := exists_add_pow_prime_eq prime x y
    rw [addPow, primeZero]
    simp only [zero_mul, add_zero]

-- Project 04 · P.M35728 · lines 30–59 · adapted
/-- An equalizer that contains the generator contains the ring it generates. -/
private theorem ringMapsAgreeOnGenerator {S T : Type*} [Ring S] [Ring T] (ζ : S)
    (F G : (Subring.closure {ζ} : Subring S) →+* T)
    (agree : F ⟨ζ, Subring.subset_closure (Set.mem_singleton ζ)⟩ =
      G ⟨ζ, Subring.subset_closure (Set.mem_singleton ζ)⟩) : F = G := by
  let R : Subring S := Subring.closure {ζ}
  have singletonInImage : ({ζ} : Set S) ⊆ ((F.eqLocus G).map R.subtype : Set S) := by
    intro x xGenerator
    have isGenerator : x = ζ := Set.mem_singleton_iff.mp xGenerator
    subst x
    exact ⟨⟨ζ, Subring.subset_closure (Set.mem_singleton ζ)⟩, agree, rfl⟩
  have closureInImage : R ≤ (F.eqLocus G).map R.subtype :=
    Subring.closure_le.mpr singletonInImage
  ext x
  obtain ⟨y, mapsAgree, yValue⟩ := closureInImage x.property
  have equalInputs : y = x := Subtype.ext yValue
  change F y = G y at mapsAgree
  simpa only [equalInputs] using mapsAgree

variable {p ℓ : ℕ} [Fact p.Prime] {σ : ℂ ≃+* ℂ}

-- Project 04 · P.M35728 · lines 23–59 · w499566 · adapted
/-- The automorphism that sends the root to its ℓth power does so modulo ℓ
on the entire cyclotomic integer ring. -/
theorem cyclotomicFrobeniusCongruence (prime : ℓ.Prime)
    (generatorAction : σ (rootOfUnity p) = rootOfUnity p ^ ℓ) {c : ℂ}
    (cIntegral : c ∈ cyclotomicIntegers p) :
    σ c - c ^ ℓ ∈ multipleSubgroup (cyclotomicIntegers p) ℓ := by
  let ζ := rootOfUnity p
  let R := cyclotomicIntegers p
  have generatorMem : ζ ∈ R := Subring.subset_closure (Set.mem_singleton ζ)
  -- σ preserves the generated ring because the image of the generator is a power of it.
  have preservesRing : R ≤ R.comap σ.toRingHom := by
    change Subring.closure {ζ} ≤ R.comap σ.toRingHom
    apply Subring.closure_le.mpr
    intro x xGenerator
    obtain rfl : x = ζ := Set.mem_singleton_iff.mp xGenerator
    change σ ζ ∈ R
    rw [show σ ζ = ζ ^ ℓ from generatorAction]
    exact R.pow_mem generatorMem ℓ
  let restricted : R →+* R :=
    (σ.toRingHom.comp R.subtype).codRestrict R (fun x => preservesRing x.property)
  let I : Ideal R := Ideal.span {(ℓ : R)}
  let reduction : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  have primeZero : (ℓ : R ⧸ I) = 0 := by
    rw [← map_natCast reduction]
    exact Ideal.Quotient.mk_singleton_self _
  let reducedPower : (R ⧸ I) →+* (R ⧸ I) := primePowerRingHom _ prime primeZero

  -- Both routes are ring maps into R/(ℓ); their values agree on ζ.
  let generator : R := ⟨ζ, generatorMem⟩
  have generatorPower : restricted generator = generator ^ ℓ :=
    Subtype.ext generatorAction
  have equalRoutes : reduction.comp restricted = reducedPower.comp reduction := by
    apply ringMapsAgreeOnGenerator ζ
    change reduction (restricted generator) = reduction generator ^ ℓ
    rw [generatorPower, map_pow]

  -- Equal reductions put the difference in the principal ideal (ℓ).
  let x : R := ⟨c, cIntegral⟩
  have equalReductions : reduction (restricted x) = reduction x ^ ℓ :=
    DFunLike.congr_fun equalRoutes x
  have differenceZero : reduction (restricted x - x ^ ℓ) = 0 := by
    rw [map_sub, map_pow, equalReductions, sub_self]
  obtain ⟨factor, difference⟩ :=
    (Ideal.Quotient.eq_zero_iff_dvd (ℓ : R) (restricted x - x ^ ℓ)).mp differenceZero
  exact ⟨(factor : ℂ), factor.property, congrArg Subtype.val difference⟩

end CyclotomicFrobeniusCongruenceTeaching
