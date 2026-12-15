# Coverage by proof and project · WIP

The library covers every import for **41 of 41 statements** and **56 of 56 entry points**.
The [verification script](../scripts/edition.py) checks recovery of the original files. Lean checking and mathematical review remain separate.

## Proofs

Each row includes the wrapper and its entire import tree. **Paths covered** counts files that recover the original bytes.
**Lean builds** counts [successful compilations](README.md#lean-build-records) with those exact imports. The same module can occur in many rows.
The [entry checks](../EntryPoints/README.md#checking-an-entry) compare conclusions with published statements separately.
A statement split across several projects needs every part. Follow a statement link for the mathematical walkthrough.

| Statement and part | Project | Paths covered | Lean builds | Library draft |
| --- | --- | ---: | ---: | --- |
| [AbcInequalityFields](../Guides/AbcInequalityFields.md) | project-13 | 3,173 / 3,173 | 1,866 / 3,173 | [Read Lean](Statements/AbcInequalityFieldsProved.lean) |
| [AbcInequalityRationals](../RATIONAL_ABC.md) | project-11 | 2,511 / 2,511 | 1,893 / 2,511 | [Read Lean](Statements/AbcInequalityRationalsProved.lean) |
| [AbcInequalityRelative · A](../Guides/AbcInequalityRelative.md) | project-13 | 3,163 / 3,163 | 1,866 / 3,163 | [Read Lean](Statements/AbcInequalityRelativeProvedA.lean) |
| [AbcInequalityRelative · B](../Guides/AbcInequalityRelative.md) | project-02 | 3,475 / 3,475 | 1,866 / 3,475 | [Read Lean](Statements/AbcInequalityRelativeProvedB.lean) |
| [ArtinHolomorphy](../Guides/ArtinHolomorphy.md) | project-zeros | 6,392 / 6,392 | 5 / 6,392 | [Read Lean](Statements/ArtinHolomorphyProved.lean) |
| [BogomolovMiyaokaYau](../Guides/BogomolovMiyaokaYau.md) | project-02 | 8,257 / 8,257 | 1,866 / 8,257 | [Read Lean](Statements/BogomolovMiyaokaYauProved.lean) |
| [BombieriLangConjecture · A](../Guides/BombieriLangConjecture.md) | project-05 | 3,503 / 3,503 | 1,866 / 3,503 | [Read Lean](Statements/BombieriLangConjectureProvedA.lean) |
| [BombieriLangConjecture · B](../Guides/BombieriLangConjecture.md) | project-01 | 3,418 / 3,418 | 1,866 / 3,418 | [Read Lean](Statements/BombieriLangConjectureProvedB.lean) |
| [BombieriLangHeights · A](../Guides/BombieriLangHeights.md) | project-04 | 6,203 / 6,203 | 1,866 / 6,203 | [Read Lean](Statements/BombieriLangHeightsProvedA.lean) |
| [BombieriLangHeights · C](../Guides/BombieriLangHeights.md) | project-05 | 3,503 / 3,503 | 1,866 / 3,503 | [Read Lean](Statements/BombieriLangHeightsProvedC.lean) |
| [BombieriLangHeights · D](../Guides/BombieriLangHeights.md) | project-09 | 4,235 / 4,235 | 1,866 / 4,235 | [Read Lean](Statements/BombieriLangHeightsProvedD.lean) |
| [BombieriLangHypersurface](../Guides/BombieriLangHypersurface.md) | project-04 | 5,859 / 5,859 | 1,866 / 5,859 | [Read Lean](Statements/BombieriLangHypersurfaceProved.lean) |
| [ClassGroupsAndFields](../Guides/ClassGroupsAndFields.md) | project-11 | 3,011 / 3,011 | 1,892 / 3,011 | [Read Lean](Statements/ClassGroupsAndFieldsProved.lean) |
| [DedekindConjecture · C](../Guides/DedekindConjecture.md) | project-zeros | 6,402 / 6,402 | 5 / 6,402 | [Read Lean](Statements/DedekindConjectureProvedC.lean) |
| [DedekindConjecture · E](../Guides/DedekindConjecture.md) | project-zeros | 6,402 / 6,402 | 5 / 6,402 | [Read Lean](Statements/DedekindConjectureProvedE.lean) |
| [EffectiveFaltingsCosets](../Guides/EffectiveFaltingsCosets.md) | project-05 | 3,876 / 3,876 | 1,866 / 3,876 | [Read Lean](Statements/EffectiveFaltingsCosetsProved.lean) |
| [EffectiveFaltings](../Guides/EffectiveFaltings.md) | project-02 | 3,873 / 3,873 | 1,866 / 3,873 | [Read Lean](Statements/EffectiveFaltingsProved.lean) |
| [EffectiveMordell](../Guides/EffectiveMordell.md) | project-03 | 3,648 / 3,648 | 1,866 / 3,648 | [Read Lean](Statements/EffectiveMordellProved.lean) |
| [EffectiveMordellSharp · A](../Guides/EffectiveMordellSharp.md) | project-03 | 2,963 / 2,963 | 1,866 / 2,963 | [Read Lean](Statements/EffectiveMordellSharpProvedA.lean) |
| [EffectiveMordellSharp · B](../Guides/EffectiveMordellSharp.md) | project-06 | 4,263 / 4,263 | 1,866 / 4,263 | [Read Lean](Statements/EffectiveMordellSharpProvedB.lean) |
| [EffectiveRidout](../Guides/EffectiveRidout.md) | project-03 | 3,003 / 3,003 | 1,866 / 3,003 | [Read Lean](Statements/EffectiveRidoutProved.lean) |
| [EffectiveRoth](../Guides/EffectiveRoth.md) | project-11 | 2,564 / 2,564 | 1,892 / 2,564 | [Read Lean](Statements/EffectiveRothProved.lean) |
| [EffectiveShafarevich](../Guides/EffectiveShafarevich.md) | project-02 | 3,268 / 3,268 | 1,866 / 3,268 | [Read Lean](Statements/EffectiveShafarevichProved.lean) |
| [EffectiveSubspace](../Guides/EffectiveSubspace.md) | project-11 | 2,716 / 2,716 | 1,892 / 2,716 | [Read Lean](Statements/EffectiveSubspaceProved.lean) |
| [ErdosSzemeredi](../Guides/ErdosSzemeredi.md) | project-03 | 3,736 / 3,736 | 1,866 / 3,736 | [Read Lean](Statements/ErdosSzemerediProved.lean) |
| [ExtendedRiemannHypothesis · B](../Guides/ERH.md) | project-zeros | 3,707 / 3,707 | 5 / 3,707 | [Read Lean](Statements/ExtendedRiemannHypothesisProvedB.lean) |
| [FourTermEquation · A](../Guides/FourTermEquation.md) | project-12 | 3,282 / 3,282 | 1,866 / 3,282 | [Read Lean](Statements/FourTermEquationProvedA.lean) |
| [FueterPolyaConjecture · A](../Guides/FueterPolyaConjecture.md) | project-07 | 3,800 / 3,800 | 1,866 / 3,800 | [Read Lean](Statements/FueterPolyaConjectureProvedA.lean) |
| [FueterPolyaConjecture · B](../Guides/FueterPolyaConjecture.md) | project-05 | 4,149 / 4,149 | 1,866 / 4,149 | [Read Lean](Statements/FueterPolyaConjectureProvedB.lean) |
| [FueterPolyaExplicit](../Guides/FueterPolyaExplicit.md) | project-03 | 3,008 / 3,008 | 1,866 / 3,008 | [Read Lean](Statements/FueterPolyaExplicitProved.lean) |
| [HeightConjecture](../Guides/HeightConjecture.md) | project-03 | 6,211 / 6,211 | 1,866 / 6,211 | [Read Lean](Statements/HeightConjectureProved.lean) |
| [LangSilvermanConjecture](../Guides/LangSilvermanConjecture.md) | project-01 | 9,943 / 9,943 | 1,866 / 9,943 | [Read Lean](Statements/LangSilvermanConjectureProved.lean) |
| [MordellPlaneCurves](../Guides/MordellPlaneCurves.md) | project-11 | 2,696 / 2,696 | 1,892 / 2,696 | [Read Lean](Statements/MordellPlaneCurvesProved.lean) |
| [PolynomialValues · A](../Guides/PolynomialValues.md) | project-07 | 3,800 / 3,800 | 1,866 / 3,800 | [Read Lean](Statements/PolynomialValuesProvedA.lean) |
| [PolynomialValues · B](../Guides/PolynomialValues.md) | project-07 | 3,818 / 3,818 | 1,866 / 3,818 | [Read Lean](Statements/PolynomialValuesProvedB.lean) |
| [SerreUniformityQuestion · WA](../Guides/SerreUniformityQuestion.md) | project-06 | 4,255 / 4,255 | 1,866 / 4,255 | [Read Lean](Statements/SerreUniformityQuestionProvedWA.lean) |
| [SerreUniformityQuestion · WB](../Guides/SerreUniformityQuestion.md) | project-04 | 3,993 / 3,993 | 1,866 / 3,993 | [Read Lean](Statements/SerreUniformityQuestionProvedWB.lean) |
| [SerreUniformityQuestion · WC](../Guides/SerreUniformityQuestion.md) | project-08 | 3,446 / 3,446 | 1,866 / 3,446 | [Read Lean](Statements/SerreUniformityQuestionProvedWC.lean) |
| [SerreUniformityQuestion · WD](../Guides/SerreUniformityQuestion.md) | project-07 | 3,480 / 3,480 | 1,866 / 3,480 | [Read Lean](Statements/SerreUniformityQuestionProvedWD.lean) |
| [ShafarevichVarieties · A](../Guides/ShafarevichVarieties.md) | project-01 | 5,781 / 5,781 | 1,866 / 5,781 | [Read Lean](Statements/ShafarevichVarietiesProvedA.lean) |
| [ShafarevichVarieties · B](../Guides/ShafarevichVarieties.md) | project-01 | 7,391 / 7,391 | 1,866 / 7,391 | [Read Lean](Statements/ShafarevichVarietiesProvedB.lean) |
| [SharpMordellConjecture](../Guides/SharpMordellConjecture.md) | project-02 | 7,575 / 7,575 | 1,866 / 7,575 | [Read Lean](Statements/SharpMordellConjectureProved.lean) |
| [SkolemPositivity](../Guides/SkolemPositivity.md) | project-03 | 2,869 / 2,869 | 1,866 / 2,869 | [Read Lean](Statements/SkolemPositivityProved.lean) |
| [SkolemProblem](../Guides/SkolemProblem.md) | project-03 | 3,109 / 3,109 | 1,866 / 3,109 | [Read Lean](Statements/SkolemProblemProved.lean) |
| [SzpiroConjecture · A](../Guides/SzpiroConjecture.md) | project-05 | 4,558 / 4,558 | 1,866 / 4,558 | [Read Lean](Statements/SzpiroConjectureProvedA.lean) |
| [SzpiroConjecture · B](../Guides/SzpiroConjecture.md) | project-10 | 4,074 / 4,074 | 1,866 / 4,074 | [Read Lean](Statements/SzpiroConjectureProvedB.lean) |
| [SzpiroConjectureSharp · F](../Guides/SzpiroConjectureSharp.md) | project-01 | 4,466 / 4,466 | 1,866 / 4,466 | [Read Lean](Statements/SzpiroConjectureSharpProvedF.lean) |
| [SzpiroConjectureSharp · Q](../Guides/SzpiroConjectureSharp.md) | project-10 | 4,074 / 4,074 | 1,866 / 4,074 | [Read Lean](Statements/SzpiroConjectureSharpProvedQ.lean) |
| [TorsionConjecture](../Guides/TorsionConjecture.md) | project-01 | 6,566 / 6,566 | 1,866 / 6,566 | [Read Lean](Statements/TorsionConjectureProved.lean) |
| [UniformBombieriLang](../Guides/UniformBombieriLang.md) | project-04 | 6,043 / 6,043 | 1,866 / 6,043 | [Read Lean](Statements/UniformBombieriLangProved.lean) |
| [UniformMordellCount](../Guides/UniformMordellCount.md) | project-08 | 3,740 / 3,740 | 1,866 / 3,740 | [Read Lean](Statements/UniformMordellCountProved.lean) |
| [UniformMordellCountSharp · C](../Guides/UniformMordellCountSharp.md) | project-03 | 4,249 / 4,249 | 1,866 / 4,249 | [Read Lean](Statements/UniformMordellCountSharpProvedC.lean) |
| [UniformMordellCountSharp · M](../Guides/UniformMordellCountSharp.md) | project-08 | 3,739 / 3,739 | 1,866 / 3,739 | [Read Lean](Statements/UniformMordellCountSharpProvedM.lean) |
| [VojtaConjecture](../Guides/VojtaConjecture.md) | project-06 | 5,087 / 5,087 | 1,866 / 5,087 | [Read Lean](Statements/VojtaConjectureProved.lean) |
| [ZilberPinkConjecture · C](../Guides/ZilberPinkConjecture.md) | project-zilber-pink | 12,518 / 12,518 | 7 / 12,518 | [Read Lean](Statements/ZilberPinkConjectureProvedC.lean) |
| [ZilberPinkHeights · C](../Guides/ZilberPinkHeights.md) | project-zilber-pink | 12,525 / 12,525 | 7 / 12,525 | [Read Lean](Statements/ZilberPinkHeightsProvedC.lean) |

## All archived files

The entry points together reach 100,327 paths. The other 154 paths include project roots and helpers.
Here each project path counts once, including unchanged statement files.

| Project | Paths covered | Archived paths | Coverage |
| --- | ---: | ---: | ---: |
| project-01 | 13,129 | 13,129 | 100.00% |
| project-02 | 11,459 | 11,459 | 100.00% |
| project-03 | 8,043 | 8,043 | 100.00% |
| project-04 | 7,806 | 7,806 | 100.00% |
| project-05 | 7,093 | 7,093 | 100.00% |
| project-06 | 6,154 | 6,154 | 100.00% |
| project-07 | 4,787 | 4,787 | 100.00% |
| project-08 | 4,667 | 4,667 | 100.00% |
| project-09 | 4,236 | 4,236 | 100.00% |
| project-10 | 4,077 | 4,077 | 100.00% |
| project-11 | 3,435 | 3,435 | 100.00% |
| project-12 | 3,283 | 3,283 | 100.00% |
| project-13 | 3,176 | 3,176 | 100.00% |
| project-zeros | 6,525 | 6,525 | 100.00% |
| project-zilber-pink | 12,611 | 12,611 | 100.00% |
| **All** | **100,481** | **100,481** | **100.00%** |

[How the library works](README.md) · [Teaching drafts and contribution opportunities](../PROGRESS.md)
