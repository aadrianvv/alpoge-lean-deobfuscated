module

public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

@[expose] public section

/-!
Project-02 P.M72380. A derivation that kills the relations descends to
the quotient if the relations also act trivially on the target module.
It vanishes if that quotient is formally unramified over the base.
-/

namespace UnramifiedQuotientDerivationsTeaching

open KaehlerDifferential

variable {R S T M : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] [AddCommGroup M] [Module R M]
  [Module T M] [IsScalarTower R T M]

-- project-02 · P.M72380 · lines 9–12 · w842595 · adapted
/-- Derivations factor through the universal differential, which is zero here. -/
theorem derivationVanishesOverUnramified [Algebra.FormallyUnramified R T]
    (derivation : Derivation R T M) : derivation = 0 := by
  ext t
  have differentialZero : KaehlerDifferential.D R T t = 0 := Subsingleton.elim _ _
  calc
    derivation t = derivation.liftKaehlerDifferential (KaehlerDifferential.D R T t) :=
      (derivation.liftKaehlerDifferential_comp_D t).symm
    _ = 0 := by rw [differentialZero, map_zero]
    _ = (0 : Derivation R T M) t := rfl

-- project-02 · P.M72380 · lines 40–60 · w660660 · adapted
omit [IsScalarTower R T M] in
/-- A chosen representative computes the descended value, independently of the choice. -/
theorem descendDerivationAlongSurjection (onto : Function.Surjective (algebraMap S T))
    [Module S M] [IsScalarTower S T M] (derivation : Derivation R S M)
    (killsKernel : ∀ s, algebraMap S T s = 0 → derivation s = 0) :
    ∃ descended : Derivation R T M, ∀ s, descended (algebraMap S T s) = derivation s := by
  let representative : T → S := Function.surjInv onto
  let value : T → M := fun t => derivation (representative t)
  have independentOfLift (s₁ s₂ : S) (sameImage : algebraMap S T s₁ = algebraMap S T s₂) :
      derivation s₁ = derivation s₂ := by
    have differenceInKernel : algebraMap S T (s₁ - s₂) = 0 := by
      rw [map_sub, sameImage, sub_self]
    apply sub_eq_zero.mp
    simpa only [map_sub] using killsKernel (s₁ - s₂) differenceInKernel
  have agreesOnImage (s : S) : value (algebraMap S T s) = derivation s :=
    independentOfLift _ s (Function.surjInv_eq onto _)

  -- Check every law on representatives; then transport the original law.
  have additive (x y : T) : value (x + y) = value x + value y := by
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    calc
      _ = derivation (a + b) := by simpa only [map_add] using agreesOnImage (a + b)
      _ = _ := by rw [derivation.map_add, agreesOnImage, agreesOnImage]
  have scalarCompatible (r : R) (x : T) : value (r • x) = r • value x := by
    obtain ⟨a, rfl⟩ := onto x
    calc
      _ = derivation (r • a) := by rw [← algebraMap.coe_smul, agreesOnImage]
      _ = _ := by rw [derivation.map_smul, agreesOnImage]
  have leibnizOnTarget (x y : T) : value (x * y) = x • value y + y • value x := by
    obtain ⟨a, rfl⟩ := onto x
    obtain ⟨b, rfl⟩ := onto y
    calc
      _ = derivation (a * b) := by simpa only [map_mul] using agreesOnImage (a * b)
      _ = a • derivation b + b • derivation a := derivation.leibniz a b
      _ = _ := by rw [agreesOnImage, agreesOnImage, algebraMap_smul, algebraMap_smul]
  let descended := Derivation.mk'
    {toFun := value, map_add' := additive, map_smul' := scalarCompatible} leibnizOnTarget
  exact ⟨descended, agreesOnImage⟩

-- project-02 · P.M72380 · lines 62–69 · w165437 · adapted
omit [IsScalarTower R T M] in
/-- Both conditions on a relation are preserved by forming the generated ideal. -/
theorem derivationAndActionVanishOnSpan [IsScalarTower R T M] (derivation : Derivation R T M) (generators : Set T)
    (generatorLaw : ∀ a ∈ generators, derivation a = 0 ∧ ∀ m : M, a • m = 0) :
    ∀ a ∈ Ideal.span generators, derivation a = 0 ∧ ∀ m : M, a • m = 0 := by
  intro a belongs
  induction belongs using Submodule.span_induction with
  | mem relation isGenerator => exact generatorLaw relation isGenerator
  | zero => simp
  | add x y _ _ xLaw yLaw =>
    obtain ⟨derivationXZero, actionXZero⟩ := xLaw
    obtain ⟨derivationYZero, actionYZero⟩ := yLaw
    refine ⟨by rw [derivation.map_add, derivationXZero, derivationYZero, add_zero], ?_⟩
    intro m
    rw [add_smul, actionXZero, actionYZero, add_zero]
  | smul coefficient x _ xLaw =>
    obtain ⟨derivationXZero, actionXZero⟩ := xLaw
    change derivation (coefficient * x) = 0 ∧ ∀ m : M, (coefficient * x) • m = 0
    refine ⟨by rw [derivation.leibniz, derivationXZero, smul_zero, actionXZero, add_zero], ?_⟩
    intro m
    rw [mul_smul, actionXZero, smul_zero]

-- project-02 · P.M72380 · lines 71–80 · w163220 · adapted
theorem derivationVanishesViaUnramifiedQuotient (generators : Set T)
    [Algebra.FormallyUnramified R (T ⧸ Ideal.span generators)] (derivation : Derivation R T M)
    (generatorLaw : ∀ a ∈ generators, derivation a = 0 ∧ ∀ m : M, a • m = 0) :
    derivation = 0 := by
  let relations := Ideal.span generators
  have relationLaw (a : T) (belongs : a ∈ relations) :
      derivation a = 0 ∧ ∀ m : M, a • m = 0 :=
    derivationAndActionVanishOnSpan derivation generators generatorLaw a belongs

  -- It is the action of relations on M, not just their derivative, that equips M
  -- with a module structure over the quotient.
  have actionFactors : Module.IsTorsionBySet T M relations :=
    fun m a => (relationLaw a.1 a.2).2 m
  let _ : Module (T ⧸ relations) M := actionFactors.module
  have : IsScalarTower T (T ⧸ relations) M := actionFactors.isScalarTower
  have : IsScalarTower R (T ⧸ relations) M := actionFactors.isScalarTower

  have killsQuotientKernel (a : T) (mapsToZero : algebraMap T (T ⧸ relations) a = 0) :
      derivation a = 0 :=
    (relationLaw a (Ideal.Quotient.eq_zero_iff_mem.mp mapsToZero)).1
  obtain ⟨descended, agreesOnImage⟩ :=
    descendDerivationAlongSurjection (T := T ⧸ relations)
      Ideal.Quotient.mk_surjective derivation killsQuotientKernel
  have descendedZero : descended = 0 := derivationVanishesOverUnramified descended
  ext a
  calc
    derivation a = descended (algebraMap T (T ⧸ relations) a) := (agreesOnImage a).symm
    _ = (0 : Derivation R T M) a := by rw [descendedZero]; rfl

end UnramifiedQuotientDerivationsTeaching
