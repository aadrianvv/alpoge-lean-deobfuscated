import RationalAbc.LocalEstimate.CharacterFactorization
import RationalAbc.LocalEstimate.WeightSupports

/-!
# The coefficient of a product at a prime power

Project 11, P.M39887. Reading of Alpöge–Anonymous–Claude.
Restrict the polynomial to a level-zero variable and read off the
coefficient at exponent p^i. Each factor at the matching slot and index
contributes its parameter. Other contributions are controlled by the
stronger relation R′ for sums of two nonzero slot degrees. This covers
both a higher power from one factor and cross terms between factors.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.WeightSums
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {A : Type} [CommRing A]

def coordAt (l : ι) (k : ℕ) (h : k < dep l) : Coordinate dep := ⟨(l, k), h⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeff_wittVariables (l : ι) {k : ℕ} (h : k < dep l) : (wittVariables p dep A l).coeff k = X (coordAt l k h) := dite_eq_left h

omit [Fintype ι] [DecidableEq ι] in
theorem multiplicative_prod {α : Type} (s : Finset α) {T : α → CoordPolynomial A dep} (h : ∀ i ∈ s, MultiplicativePolynomial p (T i)) :
    MultiplicativePolynomial p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y

omit [Fact p.Prime] in
theorem character_congr {n : ℕ} {ξ η : WittVector p A} (h : ∀ k < n, ξ.coeff k = η.coeff k) (ν : A) :
    wittCharacter c n ξ ν = wittCharacter c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_iterateFrobenius_variables (hp : (p : A) = 0) (l : ι) (i : ℕ) {k : ℕ} (hk : k < dep l) :
    (CoordinateFamily.iterateFrobenius (fun _ => i) (wittVariables p dep A) l).coeff k = X (coordAt l k hk) ^ p ^ i := by
  have hp' : (p : CoordPolynomial A dep) = 0 := by rw [← map_natCast (C : A →+* CoordPolynomial A dep), hp, map_zero]
  rw [CoordinateFamily.iterateFrobenius, coeff_iterate_frobenius hp', coeff_wittVariables l hk]

omit [Fintype ι] [DecidableEq ι] in
theorem map_characterFactor {S : Type} [CommRing S] [Algebra A S] (φ : CoordPolynomial A dep →ₐ[A] S) (l : ι) (i : ℕ) (ν : A) :
    φ (characterFactor p dep c l i ν) = wittCharacter c (dep l)
      (WittVector.map (φ : CoordPolynomial A dep →+* S) (CoordinateFamily.iterateFrobenius (fun _ => i) (wittVariables p dep A) l)) (algebraMap A S ν) := by
  have := map_wittCharacter c (dep l) (φ : CoordPolynomial A dep →+* S) (CoordinateFamily.iterateFrobenius (fun _ => i) (wittVariables p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
theorem ev_int_characterFactor (hp : (p : A) = 0) (z : ι → ℤ) (l : ι) (i : ℕ) (ν : A) :
    ev A dep (integerWittPoint p A z) (characterFactor p dep c l i ν) = wittCharacter c (dep l) (z l : WittVector p A) ν := by
  rw [map_characterFactor]
  refine character_congr (fun k hk => ?_) ν
  rw [WittVector.map_coeff, coeff_iterateFrobenius_variables hp l i hk, RingHom.coe_coe, map_pow, ev_X,
    ← coeff_iterate_frobenius hp]
  exact congrArg (·.coeff k) (iterate_frobenius_int (p := p) (S := A) (z l) i)

theorem coeff_single_via_aeval {σ : Type} [DecidableEq σ] (v : σ) (e : ℕ) (Q : MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X : Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha : ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz : (a.prod fun i k => (if i = v then (Polynomial.X : Polynomial A) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs : a = Finsupp.single v (a v) := by
        ext u
        by_cases hu : u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]

omit [Fintype ι] in
theorem coeff_characterFactor_at_power (hc : CharacterCoefficients p c) (hp : (p : A) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) (ν : A) :
    (characterFactor p dep c l i ν).coeff (Finsupp.single (coordAt l 0 hl) (p ^ i)) = ν := by
  rw [← coeff_single_via_aeval, map_characterFactor, wittCharacter_one_level hc.zero hl]
  · rw [WittVector.map_coeff, coeff_iterateFrobenius_variables hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have : p ^ i ≠ p ^ i * s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (prime_pow_ne_zero (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out : p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk' : k < dep l
    · have : coordAt l k hk' ≠ coordAt l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [coeff_iterateFrobenius_variables hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (prime_pow_ne_zero i)]
    · have hp' : (p : CoordPolynomial A dep) = 0 := by rw [← map_natCast (C : A →+* CoordPolynomial A dep), hp, map_zero]
      have h0 : (wittVariables p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [CoordinateFamily.iterateFrobenius, coeff_iterate_frobenius              hp', h0, zero_pow (prime_pow_ne_zero i), map_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_add (I J : WittMultiIndex dep) : slotDegree p (I + J) = slotDegree p I + slotDegree p J := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_single (v : Coordinate dep) (e : ℕ) : slotDegree p (Finsupp.single v e) = Pi.single v.1.1 (p ^ v.1.2 * e) := by
  funext l
  simp only [slotDegree, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]

omit [Fact p.Prime] [Fintype ι] in
theorem slotDegree_level_zero {l : ι} (hl : 0 < dep l) (e : ℕ) : slotDegree p (Finsupp.single (coordAt l 0 hl) e) = Pi.single l e := by
  simpa [coordAt] using slotDegree_single (p := p) (coordAt l 0 hl) e

omit [Fintype ι] in
theorem slotDegree_ne_zero {I : WittMultiIndex dep} (hI : I ≠ 0) : slotDegree p I ≠ 0 := by
  obtain ⟨v, hExponent⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, slotDegree_add, slotDegree_single] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (prime_pow_ne_zero _) hExponent

section respects_grid
variable {K W : Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F : DegreeSpaces K A W} {R R' : (ι → ℕ) → W → Prop}

omit [Fact p.Prime] [Fintype ι] in
theorem additive_slotDegree (hR : AdditiveRelation R) : AdditiveRelation fun I : WittMultiIndex dep => R (slotDegree p I) :=
  ⟨by rw [slotDegree_zero]; exact hR.zero, fun a b w w' h h' => by rw [slotDegree_add]; exact hR.add _ _ _ _ h h'⟩

theorem supports_characterFactor (hp : (p : A) = 0) (hR : AdditiveRelation R) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ F.G (R (Pi.single l (p ^ i)))) : F.Supports (fun I => R (slotDegree p I)) (characterFactor p dep c l i ν) := by
  intro I
  by_cases hI : (characterFactor p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_characterFactor_shape c hp l i ν I hI
  have := F.natCast_mul_mem (F.pow_mem hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this

theorem coeff_characterFactor_sub_mem (hc : CharacterCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {l l' : ι} (hl : 0 < dep l)
    (i : ℕ) {i' : ℕ} {ν : A} (hν : ν ∈ F.G (R (Pi.single l' (p ^ i')))) :
    (characterFactor p dep c l' i' ν).coeff (Finsupp.single (coordAt l 0 hl) (p ^ i)) - (if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p ^ i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [coeff_characterFactor_at_power hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI : (characterFactor p dep c l' i' ν).coeff (Finsupp.single (coordAt l 0 hl) (p ^ i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := coeff_characterFactor_shape c hp l' i' ν _ hI
  rw [slotDegree_level_zero] at hs
  have hll : l' = l := by
    by_contra hOtherSlot
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hOtherSlot] at this
    exact prime_pow_ne_zero i this
  subst hll
  have hi : p ^ i = p ^ i' * s := by simpa using congrFun hs l'
  have hSingleNonzero : ∀ n : ℕ, n ≠ 0 → (Pi.single l' n : ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (prime_pow_ne_zero i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.natCast_mul_mem (F.mul (fun w w' => hR' _ _ w w' (hSingleNonzero _ ?_) (hSingleNonzero _ (prime_pow_ne_zero _))) ?_ hν) z
    · exact mul_ne_zero (prime_pow_ne_zero _) s.succ_ne_zero
    · have := F.pow_mem hR hν (s + 1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this

theorem coeff_product_sub_mem (hc : CharacterCoefficients p c) (hp : (p : A) = 0) (hR : AdditiveRelation R)
    (hR' : ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u + u') (w + w')) {α : Type} (s : Finset α)
    {L : α → ι} {e : α → ℕ} {ν : α → A} (hν : ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p ^ e a))))
    (hn : ∀ a ∈ s, ν a ^ p ^ dep (L a) = 0) {l : ι} (hl : 0 < dep l) (i : ℕ) :
    (∏ a ∈ s, characterFactor p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (coordAt l 0 hl) (p ^ i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p ^ i))) := by
  have h1 := DegreeSpaces.Supports.coeff_prod_sub_mem (P' := fun I => R' (slotDegree p I)) (additive_slotDegree hR)
    (fun I J w w' hI hJ h h' => by rw [slotDegree_add]; exact hR' _ _ _ _ (slotDegree_ne_zero hI) (slotDegree_ne_zero hJ) h h') s
    (fun a ha => supports_characterFactor (c := c) hp hR (hν a ha)) (fun a ha => (characterFactor_multiplicative hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (coordAt l 0 hl) (p ^ i)) (by simpa using prime_pow_ne_zero (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha : a ∈ s) => coeff_characterFactor_sub_mem hc hp hR hR' hl i (hν a ha)
  rw [slotDegree_level_zero] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end respects_grid

end LinearSystems.Coordinates.WittCoordinates.WeightSums

end RationalAbcReading.LocalGeometry
