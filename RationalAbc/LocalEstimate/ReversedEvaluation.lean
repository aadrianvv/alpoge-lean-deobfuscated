import RationalAbc.LocalEstimate.DualRepresentation

/-!
# Reversed levels and homogeneous images

Project 11, P.M02900. Reading of Alpöge–Anonymous–Claude.
Substitute the parameter at level d − 1 − j for a level-j variable of
a slot of depth d. For the product of character factors, this links
the image of a fixed reversed degree to its ordinary coefficient span.
The product formula at integer points requires the parameter family to
vanish at and above each slot depth.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.DualConstruction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def evalReversed (ν : ι → ℕ → A) : CoordPolynomial K dep →ₐ[K] A := aeval fun β => ν β.1.1 (reverseLevel β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem evalReversed_X (β : Coordinate dep) : evalReversed dep K ν (X β) = ν β.1.1 (reverseLevel β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_mem_coefficientDegreeSpan (h : MultiplicativePolynomial p T) : (1 : A) ∈ coefficientDegreeSpan p K T 0 :=
  Submodule.subset_span ⟨0, slotDegree_zero, h.zero.symm⟩

theorem pow_mem_coefficientDegreeSpan (h : MultiplicativePolynomial p T) {x : A} {w : ι → ℕ} (hx : x ∈ coefficientDegreeSpan p K T w) (s : ℕ) :
    x ^ s ∈ coefficientDegreeSpan p K T (s • w) := by
  induction s with
  | zero => simpa using one_mem_coefficientDegreeSpan h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem_coefficientDegreeSpan K ih hx

theorem evalReversed_monomial_mem (h : MultiplicativePolynomial p T) (hν : ∀ l i, ν l i ∈ coefficientDegreeSpan p K T (Pi.single l (p ^ i))) (a : WittMultiIndex dep) :
    evalReversed dep K ν (monomial a 1) ∈ coefficientDegreeSpan p K T (reversedDegree p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [reversedDegree_zero, monomial_zero', map_one, map_one]
    exact one_mem_coefficientDegreeSpan h
  | add a b ha hb =>
    rw [reversedDegree_add, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem_coefficientDegreeSpan K ha hb
  | single v s =>
    rw [reversedDegree_single, ← X_pow_eq_monomial, map_pow, evalReversed_X, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact pow_mem_coefficientDegreeSpan h (hν _ _) s

variable (p K dep ν) in
def homogeneousImage (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : WittMultiIndex dep | reversedDegree p a = w}).map (evalReversed dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem monomial_mem_homogeneousImage (a : WittMultiIndex dep) : evalReversed dep K ν (monomial a 1) ∈ homogeneousImage p dep K ν (reversedDegree p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_homogeneousImage : (1 : A) ∈ homogeneousImage p dep K ν 0 := by
  have := monomial_mem_homogeneousImage (p := p) (K := K) (ν := ν) (0 : WittMultiIndex dep)
  rwa [reversedDegree_zero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_homogeneousImage {w w' : ι → ℕ} {x y : A} (hx : x ∈ homogeneousImage p dep K ν w) (hy : y ∈ homogeneousImage p dep K ν w') :
    x * y ∈ homogeneousImage p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (evalReversed dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := support_product ha
  rw [Set.mem_ofPred_eq, reversedDegree_add, show reversedDegree p b = w from hQ hb, show reversedDegree p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_homogeneousImage (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ homogeneousImage p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : Coordinate dep, ν v.1.1 v.1.2 ^ s ∈ homogeneousImage p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := monomial_mem_homogeneousImage (p := p) (K := K) (ν := ν) (Finsupp.single (reverseLevel v) s)
      rwa [reversedDegree_single, ← X_pow_eq_monomial, map_pow, evalReversed_X, reverseLevel_involutive] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_homogeneousImage
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def GradedImage (P : CoordPolynomial A dep) : Prop := ∀ I, P.coeff I ∈ homogeneousImage p dep K ν (slotDegree p I)

omit [Fact p.Prime] [Fintype ι] in
theorem gradedImage_one : GradedImage p K ν (1 : CoordPolynomial A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, slotDegree_zero]
    exact one_mem_homogeneousImage
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem GradedImage.mul {P R : CoordPolynomial A dep} (hP : GradedImage p K ν P) (hR : GradedImage p K ν R) : GradedImage p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, slotDegree_add]
  exact mul_mem_homogeneousImage (hP _) (hR _)

theorem gradedImage_characterFactor (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    GradedImage p K ν (characterFactor p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (characterFactor p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := coeff_characterFactor_shape c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (pow_mem_homogeneousImage hν l i s) z

theorem gradedImage_product (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    GradedImage p K ν (∏ l, ∏ i ∈ Finset.range M, characterFactor p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => GradedImage.mul) gradedImage_one fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => GradedImage.mul) gradedImage_one fun i _ => gradedImage_characterFactor hp hν l i

theorem character_at_zero (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : wittCharacter c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem character_eq_of_truncation {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : wittCharacter c n ξ x = wittCharacter c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem coeff_frobenius_iterate {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem ev_int_factor [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (integerWittPoint p A z) (characterFactor p dep c l i x) = wittCharacter c (dep l) (integerWittPoint p A z l) x := by
  have hx : (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) (C x) = x := (ev A dep (integerWittPoint p A z)).commutes x
  refine (map_wittCharacter c _ (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) _ _).trans ?_
  rw [hx]
  refine character_eq_of_truncation (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (integerWittPoint p A z l) = integerWittPoint p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, CoordinateFamily.iterateFrobenius, coeff_frobenius_iterate, map_pow, ← hz, coeff_frobenius_iterate]
  congr 1
  rw [wittVariables, WittVector.coeff_mk, dite_eq_left hk]
  exact ev_X _ _

omit [DecidableEq ι] in
theorem prod_reverseLevel {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : Coordinate dep, g β.1.1 (reverseLevel β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : Coordinate dep, g β.1.1 (reverseLevel β).1.2 = ∏ β : Coordinate dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm reverseLevel reverseLevel_involutive) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : Coordinate dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v hMember => ?_) fun v _ hMember => hg _ _ (not_lt.1 fun h => hMember ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hMember
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem evalReversed_int [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : evalReversed dep K ν (integerCharacterPolynomial p dep c K z) =
      ev A dep (integerWittPoint p A z) (∏ l, ∏ i ∈ Finset.range M, characterFactor p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, ev_int_factor]
  rw [← prod_reverseLevel (fun l i => wittCharacter c (dep l) (integerWittPoint p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, character_at_zero hc]) hM,
    integerCharacterPolynomial, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_wittCharacter c _ (evalReversed dep K ν : CoordPolynomial K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, evalReversed_X, ← CoordinateFamily.map_integerWittPoint (evalReversed dep K ν : CoordPolynomial K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constantCoeff_integerCharacterPolynomial (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (integerCharacterPolynomial p dep c K z) = 1 := by
  rw [integerCharacterPolynomial, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_wittCharacter, constantCoeff_X, character_at_zero hc]

end LinearSystems.Coordinates.WittCoordinates.DualConstruction

end RationalAbcReading.LocalGeometry
