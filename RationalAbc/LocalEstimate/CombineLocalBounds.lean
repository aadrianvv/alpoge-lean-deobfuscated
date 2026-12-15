import RationalAbc.LocalEstimate.LocalComparison
import RationalAbc.LocalEstimate.MultiplicativePolynomial
import RationalAbc.LocalEstimate.DualityWeights

/-!
# From the two geometric bounds to the local estimate

Choose the height F and put e = 1/E. The lower bound on σ pays for the
error 5b/σ in the upper estimate. In the lower estimate the same error
appears once per leaf, plus one more time. We also require σ³ ≤ p.

Passing from an integer to its representative modulo pⁿ preserves the
Witt truncations. Hence the model sees the same evaluation and the same
translated weight conditions. The upper estimate can be used directly.
For the lower estimate we divide at the selected point and transfer the
resulting polynomial back through the constraints.

Project 11, P.M77216. This implication takes nine inputs. At lines 161–164
the source builds d from digit blocks and invokes P.M83425 for its grid.
Here SamplingHypothesis supplies d and the eventual approximation for d.
-/

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace RationalAbcReading.LocalGeometry
open LinearSystems LinearSystems.Coordinates LinearSystems.Coordinates.GaussianGrid
open LinearSystems.Coordinates.WittCoordinates LinearSystems.ResidueGeometry
namespace PrimeGeometry.Estimates

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem closedWeight_le_open {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    weightAtMost p dep (PrimeFieldClosure p) ω γ ≤ weightBelow p dep (PrimeFieldClosure p) ω γ' :=
  fun _ hQ => mem_weightBelow_iff.2 fun a ha => lt_of_le_of_lt (RationalAbcReading.Auxiliary.mem_weightAtMost_iff.1 hQ a ha) h

private theorem openWeight_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightBelow p dep (PrimeFieldClosure p) ω γ ≤ weightBelow p dep (PrimeFieldClosure p) ω γ' :=
  fun _ hQ => mem_weightBelow_iff.2 fun a ha => lt_of_lt_of_le (mem_weightBelow_iff.1 hQ a ha) h

private theorem vanishing_antitone {y : Coordinates.WittCoordinates.CoordinateFamily p ι (PrimeFieldClosure p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    translatedWeightAbove dep (PrimeFieldClosure p) y ω θ ≤ translatedWeightAbove dep (PrimeFieldClosure p) y ω θ' :=
  fun _ hQ => fun _ ha => lt_of_le_of_lt h (hQ ha)

private theorem evaluation_mod_prime_power {n : ℕ} (hDepth : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) z) :=
  Coordinates.WittCoordinates.ev_congr fun l =>
    RationalAbcReading.LocalEstimate.truncate_integerWittPoint_eq
      (p := p) (S := PrimeFieldClosure p) (z := fun t => ((z t : ZMod (p ^ n)).val : ℤ))
      (z' := z) (l := l) (n := dep l)
      (ResidueEvaluation.ScaleComparison.representative_modEq (hDepth l) (z l))

private theorem constraint_le_weightBelow [DecidableEq ι] (N N' : ℝ) :
    ∀ x : LatticeExpression (Constraint ι (ι → ℤ)), polynomialConstraint p dep N N' x ≤ weightBelow p dep (PrimeFieldClosure p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (constraint_le_weightBelow N N' x)
  | .inf x y => sup_le (constraint_le_weightBelow N N' x) (constraint_le_weightBelow N N' y)
end Spaces

-- Imported helper from P.M52671, lines 18–22. Reprove it here for the shared word type.
private theorem leafCount_map {α β : Type} (f : α → β) (x : LatticeExpression α) : leafCount (x.map f) = leafCount x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

section Words
variable {ι : Type}

private theorem map_threshold_join {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((thresholdJoin w ws T c).map (perturbAtom e)).map (ResidueEvaluation.mapConstraint g) =
      thresholdJoin (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [thresholdJoin, LatticeExpression.joinList, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (LatticeExpression.sup _) ih

private theorem mapped_word_admissible {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : LatticeExpression (Constraint ι V)}
    (hK : K.everyAtom (Constraint.boundedBy k)) : ((K.map (perturbAtom e)).map (ResidueEvaluation.mapConstraint g)).everyAtom admissible := by
  have h : (K.map (perturbAtom e)).everyAtom fun a => admissible (ResidueEvaluation.mapConstraint g a) :=
    LatticeExpression.everyAtom.substitute (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact LatticeExpression.everyAtom.substitute (fun _ ha => ha) h
end Words

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {X : ResidueEvaluation.ResidueLabel dep → Sampling.Sample → ZMod (p ^ n)}

private theorem word_value_eq_level_eval (d : GaussianData ζ κ (slotLevel dep) X) (Y : ModelWithTails p W.M (slotLevel dep) κ)
    (hY : Y.toGaussianModel = d.gaussianModel) {s : LocalScales} {P : BoxParameters} {σ : ℝ} (hne : Nonempty (ResidueEvaluation.Digit dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : LatticeExpression (Constraint ι V)) :
    ResidueEvaluation.evalWord s ζ X σ y x =
      (x.map (ResidueEvaluation.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (originalAtom Y.toGaussianModel P) := by
  unfold ResidueEvaluation.evalWord
  rw [LatticeExpression.eval_substitute, LatticeExpression.eval_map, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact ResidueEvaluation.scaleCompatibility.eval_point_constraint d hne hA hN hΔ _ T θ
  | c ω γ => exact ResidueEvaluation.scaleCompatibility.eval_weight_constraint d hne hA hN hΔ ω γ
end Prime

theorem combineLocalBounds : LocalComparisonInput := by
  intro scale extend approximate cells upper lower unit transfer bound ι _ _ dep n c E hne hDepth hc hE
  -- First fix the parameters without reference to the prime or sampled points.
  obtain ⟨ha3, hexp, hmass, hheight⟩ := bound ι dep n c E (logRadius (c * n))
    (Fintype.card (Coordinate dep)) (auxiliaryHeight c n E) hne hDepth hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (Coordinate dep) : ℝ) with hb
  set a : ℝ := (logRadius (c * n) : ℝ) with ha
  set F : ℝ := (auxiliaryHeight c n E : ℝ) with hF
  have hasCoordinate : Nonempty (ResidueEvaluation.Digit dep) := ⟨⟨(hne.some, 0), (hDepth hne.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (Coordinate dep) := Fintype.card_pos_iff.2 hasCoordinate
  have hbOne : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hDepth hne.some).1.trans_le (hDepth hne.some).2
  have hE4 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have heQuarter : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) hE4
  have hE_inv : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : LocalScales := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have hbCube : b ≤ b ^ 3 := le_self_pow₀ hbOne (by norm_num)
  have hnaThree : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, ha3]
  have hESq : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hProduct : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have hFive : 5 * b ≤ F := by
    have hESixteen : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [hE4]
    have h1 := mul_le_mul hnaThree hESixteen (by norm_num) hna.le
    have hx := mul_le_mul hbCube h1 (by norm_num) (by positivity)
    linarith only [hx, hheight, hbOne]
  have hFOne : 1 ≤ F := by linarith
  have hScaled : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have hSquare :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbCube hESq (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [hSquare, h0, hheight]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [hScaled, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hnaThree hbOne zero_le_one hna.le, heQuarter]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex uniform hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hSigmaBound : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have hFsmall : F ≤ k * F * F := by
    have := mul_le_mul hkOne (le_mul_of_one_le_left (by linarith) hFOne : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have hσFive : 5 ≤ σ := by linarith only [hFsmall, hSigmaBound, hFive, hbOne]
  have hσpos : 0 < σ := by linarith
  have hLarge : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have heSq : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [heSq, div_div_eq_mul_div, div_one]
    linarith only [hheight, hFsmall, hSigmaBound]
  have sizes : ScaleConditions (Fintype.card (Coordinate dep)) n a e σ :=
    ⟨hb1, (hDepth hne.some).1.trans_le (hDepth hne.some).2, ⟨he0, heQuarter⟩, ⟨ha3, hexp⟩, hLarge⟩
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, hCutoff⟩ := scale _ n a e σ P sizes rfl
  have hp125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hσFive 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp125
  have hleDepth : ∀ l, dep l ≤ n := fun l => (hDepth l).2
  have lt : ∀ β : Coordinate dep, slotLevel dep β < n := fun β => lt_of_lt_of_le β.2 (hDepth β.1.1).2
  -- Use the two consequences of the block construction for the given labels.
  obtain ⟨d, eventualApproximation⟩ := ex (slotLevel dep) X lt uniform
  obtain ⟨Y, hY⟩ := extend p W n ζ (σ ^ 2) (Coordinate dep) (slotLevel dep) X d
  obtain ⟨cost, eventuallyApprox⟩ := eventualApproximation hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (eventuallyApprox.and (approximate p (Coordinate dep) (slotLevel dep) W.M (σ ^ 2) Y.toGaussianModel P cost (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, pointPolynomial, hdist, hcell⟩ := cells p ι dep
  have hRadius : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, hbOne]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toGaussianModel P D (1 / (4 * σ)) hRadius (hCutoff.trans_le hp) M
  let S : ScaledSetup p dep n a e σ := ⟨hDepth, sizes, hp, W.M, Y, pointPolynomial, ⟨π, hdist⟩, Z⟩
  have hA : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have hΔ : P.Δ = s.ε * P.N := rfl
  have hNpos : 0 < P.N := by rw [hPN]; exact mul_pos s.N_pos hσpos
  have eval_eq := word_value_eq_level_eval d Y hY hasCoordinate hA hPN hΔ y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (ValuedLattice.rel_nonneg _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ValuedLattice.rel_triangle _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ValuedLattice.rel_inf_right_le _ _ _) hF0
  -- The upper bound costs one error term.
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [eval_eq, eval_eq, map_threshold_join]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ hWitness => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * ValuedLattice.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ hσpos (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFive hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, hSigmaBound]
    · have hQ' : Q ∈ weightBelow p dep (PrimeFieldClosure p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine openWeight_mono ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le hNpos.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine vanishing_antitone (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le hNpos.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [ResidueEvaluation.scaleCompatibility.translatedWeightAbove_residue hleDepth]
          refine hWitness _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← evaluation_mod_prime_power hleDepth] at h0
      exact h0
  -- Here the number of error terms is bounded by the size of the word.
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [eval_eq, eval_eq]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (perturbAtom e)).map (ResidueEvaluation.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (mapped_word_admissible e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (perturbAtom e)).map (ResidueEvaluation.mapConstraint fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (leafCount K' : ℝ) ≤ k := by
        rw [hK', leafCount_map, leafCount_map]
        exact_mod_cast hwK
      have hError : F * ((leafCount K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one hσpos]
        have h1 : ((leafCount K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) hFive (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * gaussianMassConstant dep n a e - F * ((leafCount K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (gaussianMassConstant dep n a e - (leafCount K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * ValuedLattice.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [evaluation_mod_prime_power hleDepth]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (closedWeight_le_open (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 hNpos) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := transfer p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (ResidueEvaluation.ScaleComparison.representative_modEq (hDepth l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (constraint_le_weightBelow _ _ _ hFH)⟩

end PrimeGeometry.Estimates

end RationalAbcReading.LocalGeometry
