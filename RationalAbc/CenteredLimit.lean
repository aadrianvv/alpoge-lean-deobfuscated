import RationalAbc.InterpolationTransfer

/-!
# Centered interpolation from approximating families

The archive first approximates an atomless family by integer models,
after rescaling by inverse powers of p. A second approximation allows
extensions of the underlying lattice. The interpolation formula then
descends to the original family.

This file proves the two limit steps and the specialization to the
common weight used by the profile split. Constructing the extensions,
the approximants and their finite interpolation laws is still required.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Function Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.LinearSystems.LatticeFiltration
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {p : ℕ} [Fact p.Prime] {K Z Y : Type}
  [MetricSpace Z] [MetricCone Z] [HadamardSpace Z] [MetricSpace Y] [MetricCone Y]
  {J : ProjectiveInterpolation K Z Y} {e : OnePoint (ZMod p) ↪ OnePoint K}

-- Project 11 · P.M35418 · lines 19–35
/-- The radius of the approximation error is 3√mass/(2p^j).
Only membership of each background in the approximant's admissible
set is needed. That set may vary with j. -/
theorem TransferLaw.of_scaled_families (four : J.FourPointProbe)
    {L : OnePoint K → Z} {B : Set Z} (mass : ℝ)
    (supply : ∀ j : ℕ, ∃ (S : OnePoint K → Z) (W : Set Z), J.TransferLaw e S W ∧ B ⊆ W ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S (e s)) (L (e s)) ≤ 3 / 2 * √mass / p ^ j) :
    J.TransferLaw e L B := by
  refine TransferLaw.of_errors fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √mass)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, W, law, sub, close⟩ := supply j
  exact (((law.restrict sub).rescale j).approx four fun s => (close s).trans hj)

-- Project 11 · P.M35418 · lines 37–44
/-- Transfer a single error bound down from an extension. The larger
family only has to approximate the image of L at prime-field nodes. -/
theorem TransferError.of_extension {A A' Y' : Type}
    [CompleteValuedLattice A] [CompleteValuedLattice A'] [MetricSpace Y'] [MetricCone Y']
    {I : ProjectiveInterpolation K (LatticeFiltration A) Y}
    {I' : ProjectiveInterpolation K (LatticeFiltration A') Y'}
    {L : OnePoint K → LatticeFiltration A} {B : Set (LatticeFiltration A)}
    {L' : OnePoint K → LatticeFiltration A'} {B' : Set (LatticeFiltration A')} {ε : ℝ}
    (f : A →o A') (hv : ∀ x, val (f x) = val x) (ht : f ⊤ = ⊤)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (compat : ∀ N z s, I'.interpolate N (fun v => mapPreserving f hv ht (z v)) s =
      mapPreserving f hv ht (I.interpolate N z s))
    (four : I'.FourPointProbe) (law : I'.TransferLaw e L' B')
    (keep : ∀ b ∈ B, mapPreserving f hv ht b ∈ B')
    (close : ∀ s, dist (L' (e s)) (mapPreserving f hv ht (L (e s))) ≤ ε) :
    I.TransferError e L B ε := by
  apply TransferError.descend f hv ht hi compat
  exact (law.restrict (Set.forall_mem_image.2 keep)).approx four close

-- Project 11 · P.M90152 · lines 16–22
/-- Cancellation on each step of the background for the three pairs
of reference nodes 0, 1 and infinity. -/
def tripleBackground {A : Type} [CompleteValuedLattice A]
    (D : OnePoint (ZMod p) → LatticeFiltration A) : Set (LatticeFiltration A) :=
  {y | CancelsOnSteps (D (0 : ZMod p)) (D (1 : ZMod p)) y ∧
       CancelsOnSteps (D (0 : ZMod p)) (D OnePoint.infty) y ∧
       CancelsOnSteps (D (1 : ZMod p)) (D OnePoint.infty) y}

-- Project 11 · P.M47207 · lines 165–172
theorem mem_tripleBackground {A : Type} [CompleteValuedLattice A]
    {D : OnePoint (ZMod p) → LatticeFiltration A} {y : LatticeFiltration A}
    (opp : ∀ v w, v ≠ w → D v ⊞₂ D w = 0) (hy : ∀ v, coneInner y (D v) = 0) :
    y ∈ tripleBackground D := by
  have pair (v w) (ne : v ≠ w) : CancelsOnSteps (D v) (D w) y :=
    (IsOpposite.cancelsOnSteps_iff (opp v w ne) y).2 (by rw [hy, hy, zero_add])
  exact ⟨pair _ _ (by simp), pair _ _ (by simp), pair _ _ (by simp)⟩

-- Project 11 · P.M35418 · lines 45–51
theorem centered_of_errors {A : Type} [CompleteValuedLattice A]
    (I : ProjectiveInterpolation K (LatticeFiltration A) Y)
    (e : OnePoint (ZMod p) ↪ OnePoint K)
    (supply : ∀ D : OnePoint (ZMod p) → LatticeFiltration A,
      (∀ v w, v ≠ w → D v ⊞₂ D w = 0) → I.ThreeNodeFixed e D → ∀ ε > 0,
        I.TransferError e (fun v => D (invFun e v)) (tripleBackground D) ε)
    (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    I.CenteredInterpolation e N s := by
  intro D opp fixed y hy ω _ _
  have ok : ∀ v ∈ N, y (e v) ∈ tripleBackground D := fun v hv =>
    mem_tripleBackground opp (hy _ (Finset.mem_map_of_mem _ hv))
  have result := (TransferLaw.of_errors (supply D opp fixed)).fibre N y ok
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  have left (v) : invFun e (e v) = v := leftInverse_invFun e.injective v
  simp only [left] at result
  exact result

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
