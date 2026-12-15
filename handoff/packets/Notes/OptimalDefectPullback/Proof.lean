import P.SpecialPoints.O.OptimalSubvarietyPullbackTransfer

set_option autoImplicit false

/-!
# Transferring a defect-optimal subset to the ambient space

Restricted preimage preserves and reflects the required closed inclusions.
This identifies the allowable irreducible chains before or after restriction.
The least special superset then gives the same minimum dimension on both sides.
-/

namespace OptimalDefectPullbackTeaching

open Set
open PureShimuraBounds2.B.OptimalityTransfer

private structure ClosedPullback {A B : Type} (X : Set A) (τ : A → B)
    (sourceClosed : Set A → Prop) (ambientClosed : Set B → Prop) (S : Set B) : Prop where
  restrictClosed : ∀ Z, ambientClosed Z → sourceClosed (restrictedPreimage X τ Z)
  liftClosed : ∀ Y, sourceClosed Y →
    ∃ Z, ambientClosed Z ∧ Z ⊆ S ∧ restrictedPreimage X τ Z = Y
  reflectInclusion : ∀ Z Z', ambientClosed Z → ambientClosed Z' → Z ⊆ S →
    restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' → Z ⊆ Z'
  emptyClosed : ambientClosed ∅
  unionClosed : ∀ Y Z, ambientClosed Y → ambientClosed Z → ambientClosed (Y ∪ Z)

section IrreducibleChains

variable {A B : Type} {X : Set A} {τ : A → B}
variable {sourceClosed : Set A → Prop} {ambientClosed : Set B → Prop} {S : Set B}

-- project-zilber-pink · P.M73714 · lines 45–47 · adapted
private theorem preimageMono (X : Set A) (τ : A → B) {Y Z : Set B} (inclusion : Y ⊆ Z) :
    restrictedPreimage X τ Y ⊆ restrictedPreimage X τ Z := by
  intro x hx
  exact ⟨hx.1, inclusion hx.2⟩

private theorem strictPreimage_iff (pullback : ClosedPullback X τ sourceClosed ambientClosed S)
    {Y Z : Set B} (closedY : ambientClosed Y) (closedZ : ambientClosed Z)
    (insideY : Y ⊆ S) (insideZ : Z ⊆ S) :
    restrictedPreimage X τ Y ⊂ restrictedPreimage X τ Z ↔ Y ⊂ Z := by
  exact and_congr
    ⟨pullback.reflectInclusion Y Z closedY closedZ insideY, preimageMono X τ⟩
    (not_congr ⟨pullback.reflectInclusion Z Y closedZ closedY insideZ, preimageMono X τ⟩)

-- project-zilber-pink · P.M73714 · lines 48–52 · adapted
private theorem restrictIrreducible (pullback : ClosedPullback X τ sourceClosed ambientClosed S)
    {W : Set B} (irreducibleW : IsIrreducibleClosed ambientClosed W) (insideW : W ⊆ S) :
    IsIrreducibleClosed sourceClosed (restrictedPreimage X τ W) := by
  refine ⟨pullback.restrictClosed W irreducibleW.1, ?_, ?_⟩
  · -- An empty restriction would reflect back to the empty ambient set.
    by_contra emptyRestriction
    have restrictionInsideEmpty : restrictedPreimage X τ W ⊆ restrictedPreimage X τ ∅ := by
      intro x hx
      exact (emptyRestriction ⟨x, hx⟩).elim
    have ambientInsideEmpty := pullback.reflectInclusion W ∅ irreducibleW.1 pullback.emptyClosed
      insideW restrictionInsideEmpty
    obtain ⟨x, hx⟩ := irreducibleW.2.1
    exact ambientInsideEmpty hx
  · intro Y Z closedY closedZ cover
    obtain ⟨Y', closedY', _, rfl⟩ := pullback.liftClosed Y closedY
    obtain ⟨Z', closedZ', _, rfl⟩ := pullback.liftClosed Z closedZ
    have restrictionCover : restrictedPreimage X τ W ⊆ restrictedPreimage X τ (Y' ∪ Z') := by
      intro x hx
      exact ⟨hx.1, (cover hx).imp (·.2) (·.2)⟩
    have ambientCover := pullback.reflectInclusion W (Y' ∪ Z') irreducibleW.1
      (pullback.unionClosed Y' Z' closedY' closedZ') insideW restrictionCover
    exact (irreducibleW.2.2 Y' Z' closedY' closedZ' ambientCover).imp
      (preimageMono X τ) (preimageMono X τ)

-- project-zilber-pink · P.M73714 · lines 53–56 · adapted
private theorem liftIrreducible (pullback : ClosedPullback X τ sourceClosed ambientClosed S)
    {Y : Set A} (irreducibleY : IsIrreducibleClosed sourceClosed Y) :
    ∃ W, IsIrreducibleClosed ambientClosed W ∧ W ⊆ S ∧ restrictedPreimage X τ W = Y := by
  obtain ⟨W, closedW, insideW, rfl⟩ := pullback.liftClosed Y irreducibleY.1
  refine ⟨W, ⟨closedW, ?_, ?_⟩, insideW, rfl⟩
  · obtain ⟨x, hx⟩ := irreducibleY.2.1
    exact ⟨τ x, hx.2⟩
  · intro U V closedU closedV cover
    have restrictionCover : restrictedPreimage X τ W ⊆
        restrictedPreimage X τ U ∪ restrictedPreimage X τ V := by
      intro x hx
      exact (cover hx.2).imp (⟨hx.1, ·⟩) (⟨hx.1, ·⟩)
    have oneSide := irreducibleY.2.2 _ _
      (pullback.restrictClosed U closedU) (pullback.restrictClosed V closedV) restrictionCover
    exact oneSide.imp (pullback.reflectInclusion W U closedW closedU insideW)
      (pullback.reflectInclusion W V closedW closedV insideW)

-- project-zilber-pink · P.M73714 · lines 57–63 · adapted
private theorem restrictPreservesChainDim (pullback : ClosedPullback X τ sourceClosed ambientClosed S)
    {Z : Set B} (closedZ : ambientClosed Z) (insideZ : Z ⊆ S) :
    chainDim sourceClosed (restrictedPreimage X τ Z) = chainDim ambientClosed Z := by
  unfold chainDim
  apply congrArg sSup
  ext length
  constructor
  · -- Lift each irreducible member and reflect each strict inclusion.
    rintro ⟨sourceChain, increasing, members⟩
    choose ambientChain irreducibleAmbient insideAmbient restriction using
      fun i => liftIrreducible pullback (members i).1
    refine ⟨ambientChain, ?_, ?_⟩
    · intro i j ij
      apply (strictPreimage_iff pullback (irreducibleAmbient i).1 (irreducibleAmbient j).1
        (insideAmbient i) (insideAmbient j)).mp
      rw [restriction i, restriction j]
      exact increasing ij
    · intro i
      refine ⟨irreducibleAmbient i, pullback.reflectInclusion _ Z (irreducibleAmbient i).1
        closedZ (insideAmbient i) ?_⟩
      rw [restriction i]
      exact (members i).2
  · -- Restrict an ambient chain, using the same strict-inclusion equivalence.
    rintro ⟨ambientChain, increasing, members⟩
    have insideAmbient (i) : ambientChain i ⊆ S := (members i).2.trans insideZ
    refine ⟨fun i => restrictedPreimage X τ (ambientChain i), ?_, ?_⟩
    · intro i j ij
      exact (strictPreimage_iff pullback (members i).1.1 (members j).1.1
        (insideAmbient i) (insideAmbient j)).mpr (increasing ij)
    · intro i
      exact ⟨restrictIrreducible pullback (members i).1 (insideAmbient i),
        preimageMono X τ (members i).2⟩

end IrreducibleChains

section SpecialClosure

variable {A B : Type} {X : Set A} {τ : A → B}
variable {sourceClosed sourceSpecial : Set A → Prop}
variable {ambientClosed ambientSpecial : Set B → Prop} {S : Set B}

-- project-zilber-pink · P.M73714 · lines 64–75 · adapted
private theorem restrictPreservesDefect (pullback : ClosedPullback X τ sourceClosed ambientClosed S)
    (specialRestriction : ∀ Y, sourceSpecial Y ↔
      ∃ T, ambientSpecial T ∧ T ⊆ S ∧ Y = restrictedPreimage X τ T)
    (specialS : ambientSpecial S) (specialIsClosed : ∀ T, ambientSpecial T → ambientClosed T)
    (leastSpecialSuperset : ∀ W, IsIrreducibleClosed ambientClosed W →
      ∃ T, IsLeast {T | ambientSpecial T ∧ W ⊆ T} T)
    (dimensionMono : ∀ W W', W ⊆ W' → chainDim ambientClosed W ≤ chainDim ambientClosed W')
    {W : Set B} (irreducibleW : IsIrreducibleClosed ambientClosed W) (insideW : W ⊆ S) :
    dimensionDefect sourceClosed sourceSpecial (restrictedPreimage X τ W) =
      dimensionDefect ambientClosed ambientSpecial W := by
  obtain ⟨T, TLeast⟩ := leastSpecialSuperset W irreducibleW
  have specialT : ambientSpecial T := TLeast.1.1
  have WInT : W ⊆ T := TLeast.1.2
  have TInS : T ⊆ S := TLeast.2 ⟨specialS, insideW⟩
  -- The ambient least superset minimizes ambient dimension by monotonicity.
  have ambientMinimum : IsLeast {d : ℕ | ∃ U, ambientSpecial U ∧ W ⊆ U ∧
      chainDim ambientClosed U = d} (chainDim ambientClosed T) := by
    refine ⟨⟨T, specialT, WInT, rfl⟩, ?_⟩
    rintro _ ⟨U, specialU, WInU, rfl⟩
    exact dimensionMono T U (TLeast.2 ⟨specialU, WInU⟩)
  -- Because T is inside S, its restriction is itself a competing special superset.
  have sourceMinimum : IsLeast {d : ℕ | ∃ Y, sourceSpecial Y ∧
      restrictedPreimage X τ W ⊆ Y ∧ chainDim sourceClosed Y = d}
      (chainDim ambientClosed T) := by
    refine ⟨⟨restrictedPreimage X τ T, (specialRestriction _).mpr ⟨T, specialT, TInS, rfl⟩,
      preimageMono X τ WInT, restrictPreservesChainDim pullback (specialIsClosed T specialT) TInS⟩, ?_⟩
    rintro _ ⟨Y, specialY, restrictionInsideY, rfl⟩
    obtain ⟨U, specialU, UInS, rfl⟩ := (specialRestriction Y).mp specialY
    have closedU := specialIsClosed U specialU
    have WInU := pullback.reflectInclusion W U irreducibleW.1 closedU insideW restrictionInsideY
    rw [restrictPreservesChainDim pullback closedU UInS]
    exact dimensionMono T U (TLeast.2 ⟨specialU, WInU⟩)
  unfold dimensionDefect
  rw [sourceMinimum.csInf_eq, ambientMinimum.csInf_eq,
    restrictPreservesChainDim pullback irreducibleW.1 insideW]

-- project-zilber-pink · P.M73714 · lines 39–80 · adapted
theorem optimalRestrictionHasAmbientWitness
    (restrictClosed : ∀ Z, ambientClosed Z → sourceClosed (restrictedPreimage X τ Z))
    (liftClosed : ∀ Y, sourceClosed Y → ∃ Z, ambientClosed Z ∧ Z ⊆ S ∧ restrictedPreimage X τ Z = Y)
    (reflectInclusion : ∀ Z Z', ambientClosed Z → ambientClosed Z' → Z ⊆ S →
      restrictedPreimage X τ Z ⊆ restrictedPreimage X τ Z' → Z ⊆ Z')
    (emptyClosed : ambientClosed ∅)
    (unionClosed : ∀ Y Z, ambientClosed Y → ambientClosed Z → ambientClosed (Y ∪ Z))
    (specialRestriction : ∀ Y, sourceSpecial Y ↔
      ∃ T, ambientSpecial T ∧ T ⊆ S ∧ Y = restrictedPreimage X τ T)
    (specialS : ambientSpecial S)
    (specialIsClosed : ∀ T, ambientSpecial T → ambientClosed T)
    (leastSpecialSuperset : ∀ W, IsIrreducibleClosed ambientClosed W →
      ∃ T, IsLeast {T | ambientSpecial T ∧ W ⊆ T} T)
    (dimensionMono : ∀ W W', W ⊆ W' → chainDim ambientClosed W ≤ chainDim ambientClosed W')
    {V : Set B} (closedV : ambientClosed V) (insideV : V ⊆ S) :
    {Y | IsOptimal sourceClosed sourceSpecial (restrictedPreimage X τ V) Y} ⊆
      restrictedPreimage X τ '' {W | IsOptimal ambientClosed ambientSpecial V W} := by
  let pullback : ClosedPullback X τ sourceClosed ambientClosed S :=
    ⟨restrictClosed, liftClosed, reflectInclusion, emptyClosed, unionClosed⟩
  intro Y sourceOptimal
  obtain ⟨W, irreducibleW, insideW, rfl⟩ := liftIrreducible pullback sourceOptimal.1
  have withinV : W ⊆ V :=
    pullback.reflectInclusion W V irreducibleW.1 closedV insideW sourceOptimal.2.1
  refine ⟨W, ⟨irreducibleW, withinV, ?_⟩, rfl⟩
  intro W' irreducibleW' larger withinV'
  have insideW' : W' ⊆ S := withinV'.trans insideV
  have sameDefectW := restrictPreservesDefect pullback specialRestriction specialS
    specialIsClosed leastSpecialSuperset dimensionMono irreducibleW insideW
  have sameDefectW' := restrictPreservesDefect pullback specialRestriction specialS
    specialIsClosed leastSpecialSuperset dimensionMono irreducibleW' insideW'
  rw [← sameDefectW, ← sameDefectW']
  exact sourceOptimal.2.2 _ (restrictIrreducible pullback irreducibleW' insideW')
    ((strictPreimage_iff pullback irreducibleW.1 irreducibleW'.1 insideW insideW').mpr larger)
    (preimageMono X τ withinV')

end SpecialClosure

end OptimalDefectPullbackTeaching
