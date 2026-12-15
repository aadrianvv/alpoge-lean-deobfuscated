import RationalAbc.ScoreLimit

/-!
# The limiting gain and the selected map

For any set of nodes, the normalized maximum score has a unique
nonnegative limit. The projective map is unique when this limit
is positive. At gain zero no conclusion depends on which map is
chosen.

The L¹ distance of two weight vectors controls the change in gain.
When the two selected maps differ and both gains are positive, it
even controls their sum. Scaling all weights by p shifts the sequence
by one step and multiplies the gain by p.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M34018.
-/

open Filter Topology Polynomial
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore

section Real
variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M34018 · lines 15–27
theorem exists_response (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, Maximizes (evenWeight p ω e) N (f e) (g e)) →
      Tendsto (fun e => (score (evenWeight p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, projectiveMap (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := exists_score_limit ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, Maximizes (evenWeight p ω e) N (f e) (g e)) →
      Tendsto (fun e => (score (evenWeight p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [maxScore_eq (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := exists_stable_map ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩

-- Project 11 · P.M34018 · lines 28–37
def limitingGain (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (exists_response N ω).choose

def limitingMap (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exists_response N ω).choose_spec.choose

abbrev gain (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := limitingGain N fun _ => ω
abbrev selected (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := limitingMap N fun _ => ω

variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)

theorem maximizing_sequence_spec (f g : ℕ → (ZMod p)[X]) (h : ∀ e, Maximizes (evenWeight p ω e) N (f e) (g e)) :
    Tendsto (fun e => (score (evenWeight p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (limitingGain N ω)) ∧
      (0 < limitingGain N ω → ∀ᶠ e in atTop, projectiveMap (f e) (g e) = limitingMap N ω) :=
  (exists_response N ω).choose_spec.choose_spec f g h

-- Project 11 · P.M34018 · lines 38–57
private theorem tendsto_maxScore : Tendsto (fun e => (maxScore (evenWeight p ω e) N : ℝ) / p ^ e) atTop (𝓝 (limitingGain N ω)) := by
  obtain ⟨F, G, h⟩ := exists_maximizing_sequence ω N
  exact (maximizing_sequence_spec N ω F G h).1.congr fun e => by rw [maxScore_eq (h e)]

/-- A fixed coprime pair whose expansions attain a positive limit
determines both the limiting gain and the selected projective map. -/
theorem positive_expansion {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (score (evenWeight p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (limitingGain N ω : ℝ) = δ ∧ limitingMap N ω = projectiveMap f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < score (evenWeight p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (scale_pos e)).1 he
  have gain_eq : (limitingGain N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_maxScore N ω) hl ?_
    filter_upwards [hp] with e he
    rw [maxScore_eq (maximizes_of_positive (evenWeight_even ω e) (hc e) he)]
  refine ⟨gain_eq, ?_⟩
  obtain ⟨F, G, hFG⟩ := exists_maximizing_sequence ω N
  have h0 : 0 < limitingGain N ω := NNReal.coe_pos.1 (gain_eq ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((maximizing_sequence_spec N ω F G hFG).2 h0).and hp).exists
  rw [← h1, map_eq_of_positive (evenWeight_even ω e) (hFG e) (hc e) h2, projectiveMap_expand_pow]

-- Project 11 · P.M34018 · lines 58–78
theorem limitingGain_lipschitz : |(limitingGain N ω : ℝ) - limitingGain N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_maxScore N ω).sub (tendsto_maxScore N ω')).abs (tendsto_weight_distance ω ω')
    fun e => compare_maxScore (evenWeight_even ω' e) (evenWeight_even ω e) e 0

theorem limitingMap_switch (h : limitingMap N ω ≠ limitingMap N ω') :
    min (limitingGain N ω) (limitingGain N ω') = 0 ∨ (limitingGain N ω : ℝ) + limitingGain N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := exists_maximizing_sequence ω N
  obtain ⟨F', G', hFG'⟩ := exists_maximizing_sequence ω' N
  obtain ⟨t, hφ⟩ := maximizing_sequence_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := maximizing_sequence_spec N ω' F' G' hFG'
  refine le_of_tendsto_of_tendsto (t.add t') (tendsto_weight_distance ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he he'
  have hle := (map_eq_or_score_le_neg (evenWeight_even ω' e) (hFG' e) (hFG e).1).resolve_left
    fun hv => h (he.symm.trans (hv.symm.trans he'))
  have hle' : (score (evenWeight p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(score (evenWeight p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (scale_pos e).le
  have hlip := compare_expanded (N := N) (evenWeight p ω' e) (evenWeight p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]

-- Project 11 · P.M34018 · lines 79–87
theorem limitingGain_le : limitingGain N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := exists_maximizing_sequence ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (maximizing_sequence_spec N ω F G hFG).1 fun e => ?_
  have h : (score (evenWeight p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (evenWeight p ω e v : ℝ) := by
    exact_mod_cast score_le_weight (evenWeight p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (scale_pos e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => evenWeight_div_le ω e v

-- Project 11 · P.M34018 · lines 88–104
theorem response_mul_prime : limitingGain N (fun v => p * ω v) = p * limitingGain N ω ∧
    (0 < limitingGain N ω → limitingMap N (fun v => p * ω v) = limitingMap N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := exists_maximizing_sequence ω N
  obtain ⟨t, hφ⟩ := maximizing_sequence_spec N ω F G hFG
  obtain ⟨t', hφ'⟩ := maximizing_sequence_spec N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => evenWeight_mul_prime ω e ▸ hFG (e + 1)
  have hδ : limitingGain N (fun v => p * ω v) = p * limitingGain N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [evenWeight_mul_prime, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3

end Real

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
