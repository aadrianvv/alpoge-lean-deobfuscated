import P.AdditionalResults.U.UniformGeneralTypePointBounds
import UniformBombieriLang.CoveredSetSeparator
import UniformBombieriLang.LinearBasisDescent
import UniformBombieriLang.LinearPullback
import UniformBombieriLang.ProjectionDominance

/-!
Use a finite-extension decoder to lift each point into the given cover over
the base field. The new pieces are the polynomial-equation closures of the
images of the old pieces. Pullback bounds the inverse-image equations; the
forward image-closure degree bound is a separate hypothesis.
-/

set_option autoImplicit false

noncomputable section

open CoveredSetSeparator GT IntermediateField MvPolynomial ProjectionDominance Set
open UniformBounds2.GeneralPosition2

namespace ProjectedCover

variable {k : Type} [Field k] {N c d : ℕ} {X : Set (Fin N → k)}

private theorem cutOutLinearPreimage {M σ : ℕ}
    (f : (Fin M → k) →ₗ[k] Fin N → k)
    (u : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin M) k)
    (pullback : ∀ P, (u P).totalDegree ≤ P.totalDegree ∧ ∀ x, eval x (u P) = eval (f x) P)
    (ambientCutOut : CutOutInWeight2 σ X) : CutOutInWeight2 σ (f ⁻¹' X) := by
  obtain ⟨equations, degreeBound, cutOutBy⟩ := ambientCutOut
  refine ⟨u '' equations, ?_, ?_⟩
  · rintro Q ⟨P, fromX, rfl⟩
    exact (pullback P).1.trans (degreeBound P fromX)
  · ext y
    constructor
    · intro inPreimage Q inPulledEquations
      obtain ⟨P, fromX, rfl⟩ := inPulledEquations
      exact ((pullback P).2 y).trans ((cutOutBy.le inPreimage) P fromX)
    · intro satisfiesPulledEquations
      change f y ∈ X
      apply cutOutBy.ge
      intro P equationOfX
      exact ((pullback P).2 y).symm.trans (satisfiesPulledEquations (u P) ⟨P, equationOfX, rfl⟩)

-- Project 04 · P.M93769 · lines 111–120 · adapted
/-- Transport a given ground-field cover to extension points using the given image-degree
bound and general-type transfer. -/
theorem pushCoverToExtensionPoints
    (transferGeneralType : ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L]
      (j : K →ₐ[k] L), GeneralType2 k K → GeneralType2 k (adjoin k (range j)))
    [Algebra ℚ k] {Ω : IntermediateField ℚ k}
    (K : IntermediateField Ω k) {σ : ℕ} (rankBound : Module.rank Ω K ≤ σ)
    (ambientCutOut : CutOutInWeight2 σ X)
    (coverGroundPoints : ∀ Y : Set (Fin (N * σ) → k), CutOutInWeight2 σ Y →
      BoundedCover c c (points2 Ω Y) Y)
    (boundImageDegree : ∀ Z, CutOutInWeight2 c Z →
      ∀ f : (Fin (N * σ) → k) →ₗ[k] Fin N → k, CutOutInWeight2 d (imageClosure f Z)) :
    BoundedCover c d (points2 K X) X := by
  obtain ⟨f, decode⟩ := LinearBasisDescent.existsPaddedLinearDecoder (N := N) K rankBound
  obtain ⟨u, pullback⟩ := LinearPolynomialPullback.existsLinearPullback f
  have inverseImageCutOut : CutOutInWeight2 σ (f ⁻¹' X) :=
    cutOutLinearPreimage f u pullback ambientCutOut
  obtain ⟨sourceCover, sizeBound, coversGroundPoints, sources⟩ :=
    coverGroundPoints (f ⁻¹' X) inverseImageCutOut

  -- Taking images of a family cannot increase its cardinality.
  refine ⟨imageClosure f '' sourceCover, (encard_image_le _ _).trans sizeBound, ?_, ?_⟩
  · intro x xInTarget
    obtain ⟨y, decodes, groundCoordinates⟩ := decode x xInTarget.2
    have yInPreimage : y ∈ f ⁻¹' X := by
      change f y ∈ X
      rw [decodes]
      exact xInTarget.1
    have yIsGroundPoint : y ∈ points2 Ω (f ⁻¹' X) := by
      refine ⟨yInPreimage, fun j => ?_⟩
      obtain ⟨v, evaluates⟩ := groundCoordinates j
      exact evaluates ▸ v.property
    obtain ⟨Z, inSourceCover, yInPiece⟩ := coversGroundPoints yIsGroundPoint
    refine ⟨imageClosure f Z, ⟨Z, inSourceCover, rfl⟩, ?_⟩
    rw [← decodes]
    exact fun P vanishesOnImage => vanishesOnImage y yInPiece
  · rintro W ⟨Z, inSourceCover, rfl⟩
    obtain ⟨irreducibleZ, cutOutZ, noDominance⟩ := sources Z inSourceCover
    obtain ⟨irreducibleImage, pullsDominanceBack⟩ :=
      irreducibleImageAndDominance transferGeneralType f ambientCutOut irreducibleZ
    exact ⟨irreducibleImage, boundImageDegree Z cutOutZ f,
      fun e imageDominance => noDominance e (pullsDominanceBack e imageDominance)⟩

end ProjectedCover
