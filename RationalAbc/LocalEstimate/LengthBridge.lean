import RationalAbc.RuleRescaling
import RationalAbc.LocalEstimate.LocalEstimateProof

/-!
# The same lengths in the local estimate and the rule inequality

Project 11, P.M67108:54–61 and 69–76, with the inputs bundled as in
RuleRescaling. The model, residue family and sampled labels are fixed
before the compatible representatives are chosen. Changing those
representatives changes the evaluation of a word, never the sample.

The two developments use different constructors for constraints.
The translation respects rescaling, joint tests, the number of leaves,
the bounds on each leaf and the polynomial subspace cut out by a word.
The theorem proves the length estimate for any supplied witness. Whether
any such witness exists is a separate question. The arithmetic rule
estimate requires witnesses satisfying all the inequalities together.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates
open LinearSystems.Coordinates.GaussianGrid (leafCount)
namespace PrimeGeometry.Estimates

section Syntax
variable {ι V : Type}

def readAtom : LocalEstimate.Constraint ι V → Constraint ι V
  | .atPoint v T a => .t v T a
  | .weightCut ω γ => .c ω γ

def readWord : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V) →
    LatticeExpression (Constraint ι V)
  | .atom a => .atom (readAtom a)
  | .sup x y => .sup (readWord x) (readWord y)
  | .inf x y => .inf (readWord x) (readWord y)

theorem read_rescale (e : ℝ) (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    readWord (x.map (LocalEstimate.rescaleConstraint e)) = (readWord x).map (perturbAtom e) := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ LatticeExpression.sup hx hy
  | inf x y hx hy => exact congrArg₂ LatticeExpression.inf hx hy

theorem read_joint (w : V) (ws : List V) (T : Finset ι) (x : ℝ) :
    readWord (Preliminary.jointTest w ws T x) = thresholdJoin w ws T x := by
  induction ws with
  | nil => rfl
  | cons v vs ih => exact congrArg (LatticeExpression.sup (.atom (.t v T x))) ih

theorem read_bounded (k : ℕ) (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V))
    (h : x.All (LocalEstimate.Constraint.Bounded k)) :
    (readWord x).everyAtom (Constraint.boundedBy k) := by
  induction x with
  | atom a => cases a <;> exact h
  | sup x y hx hy => exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy => exact ⟨hx h.1, hy h.2⟩

theorem read_leaves (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    leafCount (readWord x) = Preliminary.leafCount x := by
  induction x with
  | atom a => rfl
  | sup x y hx hy => exact congrArg₂ Nat.add hx hy
  | inf x y hx hy => exact congrArg₂ Nat.add hx hy

variable [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)

theorem read_constraints (N : ℝ) (y : V → ι → ℤ)
    (x : LocalEstimate.LatticeExpression (LocalEstimate.Constraint ι V)) :
    Vanishing.constraintSpace p dep N y (readWord x) = LocalEstimate.truncatedConstraints p dep N y x := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x y hX hY => exact congrArg₂ (· ⊓ ·) hX hY
  | inf x y hX hY => exact congrArg₂ (· ⊔ ·) hX hY

theorem read_length_laws {N e : ℝ} {k : ℕ} {y : V → ι → ℤ}
    {len : LatticeExpression (Constraint ι V) → LatticeExpression (Constraint ι V) → ℝ}
    (h : LengthLaws p dep N e k y len) :
    Preliminary.LengthBounds p dep N e k y fun x x' => len (readWord x) (readWord x') := by
  refine ⟨fun _ _ => h.nonneg _ _, fun _ _ _ => h.triangle _ _ _, fun _ _ _ => h.inf_le _ _ _, ?_, ?_⟩
  · intro z w ws T T' a c hT hsub hF
    rw [read_joint]
    exact h.upper z w ws T T' a c hT hsub hF
  · intro z T a K F hT ha hK hc hz hm
    refine h.lower z T a (readWord K) F hT ha (read_bounded k K hK) ?_ hz ?_
    · rw [read_leaves]
      exact hc
    · intro G hG
      obtain ⟨hFG, hmem⟩ := hm G hG
      refine ⟨hFG, ?_⟩
      rw [read_constraints]
      exact hmem

end Syntax

/-- These data depend on the prime and the scale, and are independent of V and y. -/
structure SampledResidues {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    [NeZero p] (n : ℕ) (dep : ι → ℕ) (σ : ℝ) where
  W : Sampling.PrimeModel p
  ζ : ResidueGeometry.ResidueFamily W n
  X : ResidueEvaluation.ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)
  sampling : SamplingHypothesis ζ (σ ^ 2)
  uniform : Sampling.UniformSample (fun ω α => X α ω)

def sampledLengthModel : Preliminary.LocalLengthModel where
  Witness := by
    intro ι _ _ p _ _ n dep σ
    exact SampledResidues p n dep σ
  length := by
    intro ι _ _ p _ _ n dep σ s w V y x x'
    let t : LocalScales := ⟨s.A, s.ε, s.A_pos, s.ε_pos⟩
    exact ValuedLattice.rel (ResidueEvaluation.evalWord t w.ζ w.X σ y (readWord x))
      (ResidueEvaluation.evalWord t w.ζ w.X σ y (readWord x'))

theorem sampled_length_estimate : Preliminary.LocalLengthEstimate sampledLengthModel := by
  intro ι _ _ dep n c E hι hd hc hE
  obtain ⟨s, hA, hε, hN, hF, laws⟩ := local_estimate dep n c E hι hd hc hE
  refine ⟨⟨s.A, s.ε, s.A_pos, s.ε_pos⟩, hA, hε, hN, hF, ?_⟩
  intro p _ _ σ w V y k hk hm hp
  change SampledResidues p n dep σ at w
  have h := laws p w.W w.ζ σ w.X y k hk w.sampling w.uniform hm hp
  have h' := read_length_laws p dep h
  simp only [← read_rescale] at h'
  exact h'

end PrimeGeometry.Estimates
end RationalAbcReading.LocalGeometry
