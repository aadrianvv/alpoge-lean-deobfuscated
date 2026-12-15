import RationalAbc.LocalEstimate.CharacterProduct

/-!
# Cancelling a prefix and collecting the surviving factors

Project 11, P.M14463. Reading of Alpöge–Anonymous–Claude.
A parameter n β i is homogeneous of degree p^i at β. The degree
cutoff in NilpotentParameters forces n β i to vanish once i exceeds
D plus the level j of β. At an integer point, the product with negated
argument cancels indices below D, leaving D through D + j.

Assemble all these tails in one polynomial. For coordinate β in slot l,
index k between 0 and j uses n β (D + j − k) and Frobenius index
dep l − 1 − k. At the reversed index dep l − 1 − j, the coefficient
test recovers n β D modulo terms of degree at least two.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.WeightSums
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure NilpotentParameters (F : DegreeSpaces K A (Coordinate dep → ℕ)) (D : ℕ) (n : Coordinate dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : Coordinate dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem prime_zero_of_charP (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : DegreeSpaces K A (Coordinate dep → ℕ)} {D : ℕ} {n : Coordinate dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem NilpotentParameters.pow_mem (h : NilpotentParameters p F D n) (β : Coordinate dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.pow_mem additive_eq (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem NilpotentParameters.pow_eq_zero_of_cut (h : NilpotentParameters p F D n) (β : Coordinate dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.pow_mem β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def prefixInverse (D : ℕ) (n : Coordinate dep → ℕ → A) (β : Coordinate dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, wittCharacter c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem NilpotentParameters.prefixInverse_mem (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (β : Coordinate dep) (z : ℤ) :
    prefixInverse p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AdditiveRelation fun (m : ℕ) (w : Coordinate dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (prime_geometric_sum_le D β.1.2), hw.2⟩) (F.prod_mem hR _ fun i _ => ?_)
  refine wittCharacter_int_mem hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem NilpotentParameters.cancel_prefix (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (β : Coordinate dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, wittCharacter c (β.1.2 + 1) (z : WittVector p A) (n β i)) * prefixInverse p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacter c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), wittCharacter c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, wittCharacter c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero_of_cut β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, wittCharacter_zero_right hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, prefixInverse, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact wittCharacter_mul_neg hc (prime_zero_of_charP K) (h.nil β i) _

omit [Fintype ι] in
theorem NilpotentParameters.top_character_polynomial (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (β : Coordinate dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      wittCharacter c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using truncatedSeries_zero (S := K) hc.zero (prime_pow_ne_zero (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, wittCharacter_int_prime_pow K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [wittCharacter_int_prime_pow K hc.zero (Nat.lt_succ_self _), h.pow_eq_zero_of_cut β (by omega)]
      exact truncatedSeries_zero hc.zero (prime_pow_ne_zero _)

variable (p) in
def scaleDegrees (D : ℕ) : WittMultiIndex dep →+ (Coordinate dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def levelPairs : Finset (Σ _ : Coordinate dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem mem_levelPairs {a : Σ _ : Coordinate dep, ℕ} : a ∈ levelPairs dep ↔ a.2 ≤ a.1.1.2 := by
  simp [levelPairs]

variable (p c) in
def shiftedCharacter (D : ℕ) (n : Coordinate dep → ℕ → A) : CoordPolynomial A dep :=
  ∏ a ∈ levelPairs dep, characterFactor p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem NilpotentParameters.mem_scaledDegree (h : NilpotentParameters p F D n) (β : Coordinate dep) (e : ℕ) :
    n β (D + e) ∈ (F.comap (scaleDegrees p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [scaleDegrees, hγ, pow_add]
  · simp [scaleDegrees, hγ]

omit [Fintype ι] [CharP K p] in
theorem NilpotentParameters.mem_scaledWeight (h : NilpotentParameters p F D n) (β : Coordinate dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.comap (scaleDegrees p D)).G (HasWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comap _).mono (fun _ hs => hs ▸ hasWeights_single β hk) (h.mem_scaledDegree β _)

omit [Fintype ι] [CharP K p] in
theorem NilpotentParameters.nil' (h : NilpotentParameters p F D n) (β : Coordinate dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem NilpotentParameters.shiftedCharacter_multiplicative (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) : MultiplicativePolynomial p (shiftedCharacter p c D n) :=
  multiplicative_prod _ fun a _ => characterFactor_multiplicative hc (prime_zero_of_charP K) _ _ (h.nil' a.1 _)

theorem NilpotentParameters.coefficientDegreeSpan_le (h : NilpotentParameters p F D n) (u : ι → ℕ) :
    coefficientDegreeSpan p K (shiftedCharacter p c D n) u ≤ (F.comap (scaleDegrees p D)).G (HasWeights p u) := by
  have hg : (F.comap (scaleDegrees p D)).Supports (fun I => HasWeights p (slotDegree p I)) (shiftedCharacter p c D n) :=
    DegreeSpaces.Supports.prod (additive_slotDegree additive_hasWeights) _
      fun a ha => supports_characterFactor (prime_zero_of_charP K) additive_hasWeights (h.mem_scaledWeight a.1 (mem_levelPairs.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem NilpotentParameters.ev_int_shiftedCharacter (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (z : ι → ℤ) :
    ev A dep (integerWittPoint p A z) (shiftedCharacter p c D n) =
      ∏ β : Coordinate dep, ∏ k ∈ Finset.range (β.1.2 + 1), wittCharacter c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [shiftedCharacter, map_prod, levelPairs, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [ev_int_characterFactor (prime_zero_of_charP K), wittCharacter_stable hc.zero β.2 _ (h.nil β _), e]

theorem NilpotentParameters.coeff_sub_mem_nonlinear (h : NilpotentParameters p F D n) (hc : CharacterCoefficients p c) (β : Coordinate dep) (hl : 0 < dep β.1.1) :
    (shiftedCharacter p c D n).coeff (Finsupp.single (coordAt β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comap (scaleDegrees p D)).G (NonlinearWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := coeff_product_sub_mem hc (prime_zero_of_charP K) additive_hasWeights nonlinear_of_add (levelPairs dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.mem_scaledWeight a.1 (mem_levelPairs.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : Coordinate dep, ℕ) ∈ levelPairs dep := mem_levelPairs.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨hDistinct, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := mem_levelPairs.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, hIndex⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have hkLevel : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => hDistinct (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, hkLevel])
  refine (F.comap _).mono ?_ (h.mem_scaledDegree γ _)
  rintro s rfl
  refine ⟨by rw [← hIndex, ← he]; exact hasWeights_single γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end LinearSystems.Coordinates.WittCoordinates.WeightSums

end RationalAbcReading.LocalGeometry
