import RationalAbc.LocalEstimate.CharacterVariables
import RationalAbc.LocalEstimate.FrobeniusDescent
import RationalAbc.LocalEstimate.GradedCoefficients
import RationalAbc.LocalEstimate.CharacterValues

/-!
# Peeling off one character factor per slot

Project 11, P.M17682. Reading of Alpöge–Anonymous–Claude.
Take the linear coefficients at level zero, using zero for empty slots.
Their nilpotence lets us form a product G of characters with the same
linear coefficients as T in every level. Each factor has finite order
dividing p raised to its slot depth, giving a polynomial inverse H for G.

The linear coefficients of T H vanish. Frobenius descent gives T H as
the expansion of a new multiplicative polynomial. The slot degree cutoff
drops from p^(M+1) to p^M. Induction factors this smaller polynomial, and
expansion increases each Frobenius index by one.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def characterFactor (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : CoordPolynomial A dep :=
  wittCharacter c (dep l) (CoordinateFamily.iterateFrobenius (fun _ => i) (wittVariables p dep A) l) (C ν)

section wittCharacter
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem character_congr (h : ∀ k < n, ξ.coeff k = η.coeff k) : wittCharacter c n ξ ν = wittCharacter c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem series_at_zero (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem character_eq_one_of_zero_arguments (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : wittCharacter c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, series_at_zero hc]

private theorem character_pow_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : wittCharacter c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ wittCharacter c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_wittCharacter,
      character_eq_one_of_zero_arguments hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end wittCharacter

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_variable_at (l : ι) (k : ℕ) (h : k < dep l) : (wittVariables p dep A l).coeff k = X (Factorization.coord l k h) :=
  Factorization.coeff_wittVariables (Factorization.coord l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem ev_characterFactor (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : CoordinateFamily p ι S) :
    ev A dep z (characterFactor p dep c l i ν) = wittCharacter c (dep l) (CoordinateFamily.iterateFrobenius (fun _ => i) z l) (algebraMap A S ν) := by
  have h := map_wittCharacter c (dep l) (ev A dep z : CoordPolynomial A dep →+* S) (CoordinateFamily.iterateFrobenius (fun _ => i) (wittVariables p dep A) l) (C ν)
  have hC : (ev A dep z : CoordPolynomial A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (character_congr fun k hk => ?_)
  rw [WittVector.map_coeff, Factorization.coeff_iterateFrobenius (Factorization.prime_zero_in_algebra hp _), Factorization.coeff_iterateFrobenius (Factorization.prime_zero_in_algebra hp _),
    map_pow, coeff_variable_at l k hk, RingHom.coe_coe, ev_X]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem characterFactor_expansion (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    characterFactor p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (Factorization.coord l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [characterFactor, wittCharacter, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Factorization.coeff_iterateFrobenius (Factorization.prime_zero_in_algebra hp _), coeff_variable_at l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem characterFactor_graded {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    characterFactor p dep c l i ν ∈ Factorization.gradedPolynomials p dep Φ := by
  rw [characterFactor_expansion hp]
  refine prod_mem fun k _ => sum_mem fun j _ => Factorization.monomial_mem_gradedPolynomials ?_
  have e : slotDegree p (Finsupp.single (Factorization.coord l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [Factorization.slotDegree_single_coord, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem characterFactor_pow_eq_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    characterFactor p dep c l i ν ^ p ^ dep l = 1 :=
  character_pow_eq_one hc (Factorization.prime_zero_in_algebra hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_characterFactor (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (characterFactor p dep c l i ν) = characterFactor p dep c l (i + 1) ν := by
  rw [← ev_variables (p := p) (expand p _), ← Factorization.ev_frobenius hp, ev_characterFactor hp]
  rfl

omit [Fintype ι] in
private theorem linearCoeff_characterFactor (hc : CharacterCoefficients p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : Coordinate dep) :
    (characterFactor p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (Factorization.coord l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← series_at_zero (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have hLinearCoeff : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (Factorization.coord l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : CoordPolynomial A dep).coeff
        (Finsupp.single v 1) = if Factorization.coord l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [characterFactor_expansion hp, Factorization.linearCoeff_prod v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => hLinearCoeff k]
  obtain ⟨⟨l', k'⟩, hkDepth⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', hkDepth⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : Coordinate dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : Coordinate dep => u.1.1) e).symm

end fac

theorem characterFactor_multiplicative {c : ℕ → ℕ} (hc : CharacterCoefficients p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : MultiplicativePolynomial p (characterFactor p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← ev_zero (p := p), ev_characterFactor hp]
    refine character_eq_one_of_zero_arguments hc.zero fun k => ?_
    rw [Factorization.coeff_iterateFrobenius hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [ev_characterFactor hp, ev_characterFactor hp, ev_characterFactor hp, Factorization.iterateFrobenius_add, Pi.add_apply]
    exact hc.add S (Factorization.prime_zero_in_algebra hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_characterFactor_shape (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : WittMultiIndex dep)
    (hI : (characterFactor p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, slotDegree p I = Pi.single l (p ^ i * s) ∧ (characterFactor p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ Factorization.gradedPowers (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := Factorization.exists_multiple_of_mem_gradedPowers h0 (characterFactor_graded hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem MultiplicativePolynomial.descend_of_linear_coeff_zero {A : Type} [CommRing A] (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : MultiplicativePolynomial p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : CoordPolynomial A dep, MultiplicativePolynomial p T' ∧ expand p T' = T :=
  Factorization.descend_of_linear_coeff_zero hp h h1

private theorem MultiplicativePolynomial.factor_step {c : ℕ → ℕ} (hc : CharacterCoefficients p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : MultiplicativePolynomial p T) :
    ∃ (ν : ι → A) (T' : CoordPolynomial A dep), (∀ l, ν l ∈ coefficientDegreeSpan p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      MultiplicativePolynomial p T' ∧ (∀ I, T'.coeff I ∈ coefficientDegreeSpan p K T (p • slotDegree p I)) ∧
      T = expand p T' * ∏ l, characterFactor p dep c l 0 (ν l) := by
  have := Factorization.graded_coefficientDegreeSpan K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (Factorization.coord l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ coefficientDegreeSpan p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := Factorization.coeff_mem_coefficientDegreeSpan (p := p) K T (Finsupp.single (Factorization.coord l 0 h0) 1)
      rwa [Factorization.slotDegree_single_coord, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact Factorization.linearCoeff_nilpotent hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, MultiplicativePolynomial p (characterFactor p dep c l 0 (ν l)) := fun l => characterFactor_multiplicative hc hp l 0 (hnil l)
  set G : CoordPolynomial A dep := ∏ l, characterFactor p dep c l 0 (ν l) with hG
  have hLinear : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, Factorization.linearCoeff_prod v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => linearCoeff_characterFactor hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (Factorization.linearCoeff_eq_prime_pow hp h v.1.1 h0 v.1.2 v.2).symm
  have hConstant : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : CoordPolynomial A dep := ∏ l, characterFactor p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), characterFactor_pow_eq_one hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have hResidual : MultiplicativePolynomial p (T * H) :=
    (Factorization.multiplicativePolynomials p dep A).mul_mem h (prod_mem fun l _ => pow_mem (Factorization.mem_multiplicativePolynomials.2 (hfac l)) _)
  have hiso : T * H ∈ Factorization.gradedPolynomials p dep (coefficientDegreeSpan p K T) :=
    (Factorization.gradedPolynomials p dep _).mul_mem (Factorization.coeff_mem_coefficientDegreeSpan K T) (prod_mem fun l _ => pow_mem (characterFactor_graded hp (hmem l)) _)
  have hLinearCoeff : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := Factorization.linearCoeff_mul v (T * H) G
    rw [hT, hConstant, hResidual.zero, mul_one, one_mul, hLinear] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := hResidual.descend_of_linear_coeff_zero hp hLinearCoeff
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← Factorization.slotDegree_nsmul]
  exact hiso _

theorem MultiplicativePolynomial.exists_factorization {c : ℕ → ℕ} (hc : CharacterCoefficients p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : CoordPolynomial A dep} (h : MultiplicativePolynomial p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ slotDegree p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ coefficientDegreeSpan p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, characterFactor p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := Factorization.prime_zero_in_algebra (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := Factorization.exists_positive_slotDegree hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨frontParameter, T', hmem, hnil, hT', hcoeff, e⟩ := h.factor_step hc K hp
    have hle : ∀ w, coefficientDegreeSpan p K T' w ≤ coefficientDegreeSpan p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ slotDegree p I l → T'.coeff I = 0 := fun I l hl => by
      have : coefficientDegreeSpan p K T (p • slotDegree p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, hJ, rfl⟩
        refine hM J l ?_
        rw [hJ, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, hTailNil, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (frontParameter l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact hTailNil l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expand_characterFactor hp l i (ν l i)]
      rfl

variable (p dep) in
def integerCharacterPolynomial (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : CoordPolynomial K dep :=
  ∏ β : Coordinate dep, wittCharacter c (dep β.1.1) (integerWittPoint p (CoordPolynomial K dep) z β.1.1) (X β)

end LinearSystems.Coordinates.WittCoordinates

end RationalAbcReading.LocalGeometry
