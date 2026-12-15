import RationalAbc.LocalEstimate.TraceSpace

/-!
# Representatives in each coordinate

Project 11, P.M35010. Reading of Alpöge–Anonymous–Claude.
Membership of a tuple of quotient classes is tested on its array of
representatives. Surjectivity of the quotient map gives a simultaneous
choice of representatives for any tuple.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems
universe u

namespace Representatives
open SubmoduleModel SubmoduleModel.Sub ValuedSpace
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section SubmoduleSequence
variable {M : SubmoduleModel.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem mk_mem_iff {S : (SubmoduleModel.subquotientModel A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p : ι × κ => (x p.1).1 p.2) ∈ (quotientEmbed S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩

omit [Fintype ι] in
theorem exists_representatives (y : ι → (SubmoduleModel.subquotientModel A B hBA).W) : ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩

end SubmoduleSequence
end Representatives
end LinearSystems

end RationalAbcReading.LocalGeometry
