import ErdosSzemeredi.TinyEntropyContraction

/-!
# Transfer tiny-entropy contraction to a finer observation

Knowing the finer observation `W` determines both side labels and the
sum on the support. Thus conditioning on `W` cannot leave more
uncertainty about the left summand than conditioning on the triple.

Source: project 03, `P.M46938` 12–15, 25–29, 60 and `P.M79585` 366–371.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy (prod_is_probability)
open scoped Classical

-- Project 03 · P.M46938 · lines 12–15 · w003576
/-- The exact six-law hypothesis of the original endpoint. Only nonnegativity
and refinement monotonicity are needed here, but the original type keeps all six. -/
abbrev TinyEntropyRefinementLaws : Prop :=
  ∀ {Ω A B C : Type} (μ : FiniteDistribution Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C),
    μ.IsProbability →
      0 ≤ μ.condEntropy X Y ∧
      μ.condEntropy X Y ≤ μ.partitionEntropy X ∧
      μ.partitionEntropy X ≤ Real.log (μ.supp.image X).card ∧
      (μ.IsDeterminedBy Z Y → μ.condEntropy X Z ≤ μ.condEntropy X Y) ∧
      (μ.IsDeterminedBy Y X → μ.condEntropy X Y = 0) ∧
      μ.condEntropy (fun ω => (X ω, Z ω)) Y =
        μ.condEntropy Z Y + μ.condEntropy X (fun ω => (Y ω, Z ω))

-- Project 03 · P.M46938 · lines 25–29 · w022230
/-- With very small side entropies, the retained summand contracts under
any observation that determines the labels and sum on the product support. -/
abbrev TinyEntropyCopyBoundStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ {Ω₁ Ω₂ G A B C : Type} [AddCommGroup G]
      (μ₁ : FiniteDistribution Ω₁) (μ₂ : FiniteDistribution Ω₂)
      (X : Ω₁ → G) (leftLabel : Ω₁ → A) (Y : Ω₂ → G) (rightLabel : Ω₂ → B)
      (W : Ω₁ × Ω₂ → C),
      μ₁.IsProbability → μ₂.IsProbability →
      (μ₁.abelianProd μ₂).IsDeterminedBy W (fun ω => (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)) →
      μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel < Real.exp (-21 / ε) →
      (μ₁.abelianProd μ₂).condEntropy (fun ω => X ω.1) W ≤
        ε * (μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel)

-- Project 03 · P.M46938 · line 60 · w435369
-- Project 03 · P.M79585 · lines 366–371 · w180964
/-- The public tiny-entropy branch, with precisely its original law
hypothesis and refinement relation. -/
theorem smallEntropySummandRecoveryFromLaws :
    TinyEntropyRefinementLaws → TinyEntropyCopyBoundStatement := by
  intro laws ε hPositive hAtMostOne Ω₁ Ω₂ G A B C _ μ₁ μ₂ X leftLabel Y rightLabel W
    h₁ h₂ hDetermines hTiny
  let joint := μ₁.abelianProd μ₂
  let leftSummand : Ω₁ × Ω₂ → G := fun ω => X ω.1
  let labelledSum : Ω₁ × Ω₂ → A × B × G :=
    fun ω => (leftLabel ω.1, rightLabel ω.2, X ω.1 + Y ω.2)
  have hJoint : joint.IsProbability := prod_is_probability h₁ h₂
  have hLeftEntropy : 0 ≤ μ₁.condEntropy X leftLabel := (laws μ₁ X leftLabel leftLabel h₁).1
  have hRightEntropy : 0 ≤ μ₂.condEntropy Y rightLabel := (laws μ₂ Y rightLabel rightLabel h₂).1
  have hAfterTriple : joint.condEntropy leftSummand labelledSum ≤
      ε * (μ₁.condEntropy X leftLabel + μ₂.condEntropy Y rightLabel) :=
    labelledSumEntropyContractsOfTinySides hPositive hAtMostOne μ₁ μ₂ X leftLabel Y rightLabel
      h₁ h₂ hLeftEntropy hRightEntropy hTiny
  have hFinerCostsNoMore : joint.condEntropy leftSummand W ≤ joint.condEntropy leftSummand labelledSum :=
    (laws joint leftSummand labelledSum W hJoint).2.2.2.1 hDetermines
  exact hFinerCostsNoMore.trans hAfterTriple

end ErdosSzemerediTeaching
