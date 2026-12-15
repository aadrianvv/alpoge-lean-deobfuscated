import RationalAbc.LocalEstimate.MultiplicativePolynomial
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Descending a multiplicative polynomial through Frobenius

Project 11, P.M41683. Reading of Alpöge–Anonymous–Claude.
Assume p vanishes in the coefficient ring. If every linear coefficient
vanishes then the first Witt derivatives vanish, hence so do all partials.
Every exponent occurring in the support is divisible by p, since any
other exponent would be a unit. Divide the exponents by p and keep the
coefficients unchanged. To see multiplicativity after division, test
the addition identity on two disjoint sets of variables and use the
injectivity of expansion.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

namespace LinearSystems.Coordinates.WittCoordinates.Factorization
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem coeff_frobenius (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k

theorem coeff_frobenius_iterate (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', coeff_frobenius hp, ih, ← pow_mul, ← pow_succ]

theorem coeff_iterateFrobenius (hp : (p : S) = 0) (i : ι → ℕ) (z : CoordinateFamily p ι S) (l : ι) (k : ℕ) :
    (CoordinateFamily.iterateFrobenius i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  coeff_frobenius_iterate hp _ _ _

theorem iterateFrobenius_add (i : ι → ℕ) (x y : CoordinateFamily p ι S) : CoordinateFamily.iterateFrobenius i (x + y) = CoordinateFamily.iterateFrobenius i x + CoordinateFamily.iterateFrobenius i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem prime_zero_in_algebra {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S] [Algebra A S] :
    (p : S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem coeff_wittVariables (v : Coordinate dep) : (wittVariables p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left v.2]
  rfl

theorem ev_frobenius (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : CoordinateFamily p ι S) (Q : CoordPolynomial A dep) :
    ev A dep (CoordinateFamily.iterateFrobenius (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have : ev A dep (CoordinateFamily.iterateFrobenius (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_X, coeff_iterateFrobenius (prime_zero_in_algebra hp S), AlgHom.comp_apply, expand_X, map_pow, ev_X, pow_one]
  rw [this, AlgHom.comp_apply]

variable (p dep A) in
def taggedVariables (b : Bool) : CoordinateFamily p ι (MvPolynomial (Bool × Coordinate dep) A) :=
  CoordinateFamily.map ((rename (Prod.mk b) : CoordPolynomial A dep →ₐ[A] _) : CoordPolynomial A dep →+* MvPolynomial (Bool × Coordinate dep) A) (wittVariables p dep A)

theorem expand_taggedVariables (hp : (p : A) = 0) (b : Bool) :
    CoordinateFamily.map ((expand p (σ := Bool × Coordinate dep) (R := A) :) : _ →+* _) (taggedVariables p dep A b) =
      CoordinateFamily.iterateFrobenius (fun _ => 1) (taggedVariables p dep A b) := by
  funext l
  ext1 k
  rw [coeff_iterateFrobenius (prime_zero_in_algebra hp _)]
  simp only [CoordinateFamily.map, taggedVariables, WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · have e : rename (Prod.mk b) (X ⟨(l, k), h⟩ : CoordPolynomial A dep) = X (b, (⟨(l, k), h⟩ : Coordinate dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out : p.Prime).ne_zero]

theorem add_of_tagged_identity {T : CoordPolynomial A dep}
    (h : ev A dep (taggedVariables p dep A false + taggedVariables p dep A true) T =
      ev A dep (taggedVariables p dep A false) T * ev A dep (taggedVariables p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : CoordinateFamily p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × Coordinate dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ : ∀ b l, WittVector.truncate (dep l) (CoordinateFamily.map (ψ : _ →+* S) (taggedVariables p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk : (wittVariables p dep A l).coeff k = X ⟨(l, k), k.2⟩ := coeff_wittVariables ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, CoordinateFamily.map, taggedVariables, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := ev_congr (K := A) (hψ false)
  have hy := ev_congr (K := A) (hψ true)
  have hxy : ev A dep (CoordinateFamily.map (ψ : _ →+* S) (taggedVariables p dep A false) +
      CoordinateFamily.map (ψ : _ →+* S) (taggedVariables p dep A true)) = ev A dep (x + y) :=
    ev_congr fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, map_ev, map_ev, map_ev, CoordinateFamily.map_add, hx, hy, hxy] at this
  exact this

theorem exists_expand_of_pderiv_zero {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A} (h : ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra hNotDvd
    have hExponent : a v ≠ 0 := fun h0 => hNotDvd (h0 ▸ dvd_zero p)
    have e : a - Finsupp.single v 1 + Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hExponent))
    have e' : (((a - Finsupp.single v 1 : σ →₀ ℕ) v : ℕ) : A) + 1 = (a v : A) := by
      have := congrArg (fun f : σ →₀ ℕ => ((f v : ℕ) : A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu : IsUnit (a v : A) := by
      have : IsCoprime (p : A) (a v : A) := (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hNotDvd).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem multiplicative_of_expand (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : MultiplicativePolynomial p (expand p T)) : MultiplicativePolynomial p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] at this
  add := add_of_tagged_identity <| expand_injective (Fact.out : p.Prime).pos <| by
    rw [map_mul, map_ev, map_ev, map_ev, CoordinateFamily.map_add, expand_taggedVariables hp, expand_taggedVariables hp, ← iterateFrobenius_add,
      ev_frobenius hp, ev_frobenius hp, ev_frobenius hp, h.add]

theorem descend_of_linear_coeff_zero [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : CoordPolynomial A dep}
    (h : MultiplicativePolynomial p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : CoordPolynomial A dep, MultiplicativePolynomial p T' ∧ expand p T' = T := by
  have hd : ∀ v : Coordinate dep, pderiv v T = 0 := fun v =>
    partial_zero_of_first_derivatives_zero (p := p) (fun u _ => by rw [h.derivative_eigen, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := exists_expand_of_pderiv_zero hp hd
  exact ⟨T', multiplicative_of_expand hp h, rfl⟩

end LinearSystems.Coordinates.WittCoordinates.Factorization

end RationalAbcReading.LocalGeometry
