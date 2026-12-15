import RationalAbc.LocalEstimate.ShiftedCharacter

/-!
# Comparing two factorizations of the shifted product

Project 11, P.M89247. Reading of Alpöge–Anonymous–Claude.
Factor the shifted character again by slots. Its parameter at the reversed
index differs from the original parameter at D by terms of strictly higher
level moment and unchanged slot weights. Multiplication propagates this
strict estimate to each monomial.

At integer points the omitted factors have indices at least the slot
depth. Their product minus one belongs to the subspace of normalized
weight at least p. This is a separate estimate from the one for monomials.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.WeightSums
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : DegreeSpaces K A (Coordinate dep → ℕ)} {D : ℕ} {n : Coordinate dep → ℕ → A}

variable (p c) in
structure ReversedFactors (F : DegreeSpaces K A (Coordinate dep → ℕ)) (D : ℕ) (n : Coordinate dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.comap (scaleDegrees p D)).G (HasWeights p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : shiftedCharacter p c D n = ∏ l, ∏ i ∈ Finset.range M, characterFactor p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem exists_degree_cutoff [DecidableEq ι] (T : CoordPolynomial A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ slotDegree p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => slotDegree p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem NilpotentParameters.exists_reversedFactors (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) : ∃ M ν, ReversedFactors p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := exists_degree_cutoff (p := p) (shiftedCharacter p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.shiftedCharacter_multiplicative hc).exists_factorization hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.coefficientDegreeSpan_le _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem ReversedFactors.parameter_sub_mem (g : ReversedFactors p c F D n M ν) (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (β : Coordinate dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.comap (scaleDegrees p D)).G (MomentLT p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := coeff_product_sub_mem hc (prime_zero_of_charP K) additive_hasWeights nonlinear_of_add (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.comap _).mono (fun _ => NonlinearWeights.momentLT_single) ?_
  simpa using sub_mem (h.coeff_sub_mem_nonlinear hc β hl) h1

theorem ReversedFactors.lead (g : ReversedFactors p c F D n M ν) (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (a : WittMultiIndex dep) :
    ∏ β : Coordinate dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.comap (scaleDegrees p D)).G (MomentLT p a) := by
  have hle : ∀ a s : WittMultiIndex dep, MomentLT p a s → MomentLE p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.comap (scaleDegrees p D)).G (MomentLE p (Finsupp.single β 1)) := fun β =>
    (F.comap _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.mem_scaledDegree β 0)
  have := (F.comap (scaleDegrees p D)).prod_sub_prod_mem additive_momentLE hle momentLT_add_momentLE Finset.univ
    (fun β _ => (F.comap _).pow_mem additive_momentLE (hn β) (a β))
    fun β _ => (F.comap _).pow_sub_pow_mem additive_momentLE hle momentLT_add_momentLE (hn β) (g.parameter_sub_mem h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem prod_coordinates {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : Coordinate dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨coordAt a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem ReversedFactors.point_sub_mem (g : ReversedFactors p c F D n M ν) (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (z : ι → ℤ) :
    ∏ β : Coordinate dep, wittCharacter c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : Coordinate dep, ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacter c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_pos (p := p)
  have hWeightMono : ∀ w w' : Coordinate dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => wittCharacter c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : Coordinate dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [prod_coordinates fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (integerWittPoint p A z) (shiftedCharacter p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => ev_int_characterFactor (prime_zero_of_charP K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_univ _ fun l _ => F.prod_mem_univ _ fun i _ =>
      wittCharacter_int_mem hc.zero (F.pow_mem_univ (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_sub_one_mem hWeightMono _ fun l _ => F.prod_sub_one_mem hWeightMono _ fun i hi => ?_
    refine wittCharacter_int_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_univ (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hWeightMono _ _ (hs.prime_le_shiftedWeight (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.ev_int_shiftedCharacter hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hWeightMono w w' hw) h4 h3

end LinearSystems.Coordinates.WittCoordinates.WeightSums

end RationalAbcReading.LocalGeometry
