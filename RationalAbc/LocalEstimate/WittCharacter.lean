import RationalAbc.LocalEstimate.ArtinHasseCoefficients
import Mathlib.RingTheory.WittVector.Identities

/-!
# A multiplicative character of additive Witt vectors

Project 11, P.M17840 and P.M61187. Reading of Alpöge–Anonymous–Claude.
For each k < n evaluate the integral series at ξₖ X^(p^k) and multiply.
Its Euler equation has the ghost components as coefficients at powers
of p. Their additivity and uniqueness of the solution give the product
law modulo X^(p^n) over a characteristic-zero polynomial ring.

Specialize the universal coordinates and put X = ν with ν^(p^n) = 0.
Reduction modulo p supplies a single sequence of natural numbers with
the resulting identity in every commutative ring where p vanishes.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M17840
section
namespace LinearSystems.Coordinates.WittCoordinates.ArtinHasse
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def coordinateProduct {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem map_coordinateProduct {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (coordinateProduct b n ξ ν) = coordinateProduct (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [coordinateProduct, WittVector.map_coeff]

variable {T : Type*} [CommRing T]

theorem coordinateProduct_eq_comp (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    coordinateProduct (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (partialSeries b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [coordinateProduct, partialSeries, WittVector.map_coeff, sum_comp]

theorem ghost_summand_congr (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (pPowerSum p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (pPowerSum p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [pPowerSum, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)

theorem ghost_sum (n : ℕ) (ξ : WittVector p T) :
    pPowerSum p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem coordinateProduct_congruence {b : ℕ → T} {n : ℕ} (hb : EulerCongruence (p ^ n) (partialSeries b (p ^ n)) (pPowerSum p (fun _ => 1) n))
    (ξ : WittVector p T) : EulerCongruence (p ^ n) (coordinateProduct (fun i => C (b i)) n (WittVector.map C ξ) X)
      (pPowerSum p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [coordinateProduct_eq_comp, ghost_sum]
  exact EulerCongruence.prod _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (ghost_summand_congr n k _)

theorem constant_coordinateProduct {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (coordinateProduct (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coordinateProduct_eq_comp, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, coeff_partialSeries b (pow_pos hp.out.pos n), hb]

theorem coordinateProduct_add_congr [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (hbZero : b 0 = 1)
    (hb : EulerCongruence (p ^ n) (partialSeries b (p ^ n)) (pPowerSum p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ coordinateProduct (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      coordinateProduct (fun i => C (b i)) n (WittVector.map C ξ) X * coordinateProduct (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (coordinateProduct_congruence hb ξ).mul (coordinateProduct_congruence hb η)
  have e : pPowerSum p (fun j => WittVector.ghostComponent j ξ) n + pPowerSum p (fun j => WittVector.ghostComponent j η) n =
      pPowerSum p (fun j => WittVector.ghostComponent j (ξ + η)) n := by
    simp only [pPowerSum, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (coordinateProduct_congruence hb (ξ + η)).unique_mod h ?_ (constant_pPowerSum hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, constant_coordinateProduct hbZero, mul_one]

theorem coordinateProduct_add {b : ℕ → ℤ_[p]} {n : ℕ} (hbZero : b 0 = 1)
    (hb : EulerCongruence (p ^ n) (partialSeries b (p ^ n)) (pPowerSum p (fun _ => 1) n)) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    coordinateProduct (fun i => f (b i)) n (ξ + η) ν = coordinateProduct (fun i => f (b i)) n ξ ν * coordinateProduct (fun i => f (b i)) n η ν := by
  let x : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g : MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx : WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy : WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [map_partialSeries, map_pPowerSum, map_one] at hb'
  have h := map_dvd G (coordinateProduct_add_congr (by simp [hbZero]) hb' x y)
  have hX : G X = ν := by simp [G]
  have hf (i : ℕ) : G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, map_coordinateProduct, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h

end LinearSystems.Coordinates.WittCoordinates.ArtinHasse
end

-- Project 11 · P.M61187
section
namespace LinearSystems.Coordinates.WittCoordinates
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def wittCharacter (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure CharacterCoefficients (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    wittCharacter c n (ξ + η) ν = wittCharacter c n ξ ν * wittCharacter c n η ν

theorem map_wittCharacter (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (wittCharacter c n ξ ν) = wittCharacter c n (WittVector.map f ξ) (f ν) := by
  simp [wittCharacter, WittVector.map_coeff]

theorem exists_characterCoefficients : ∃ c, CharacterCoefficients p c := by
  obtain ⟨b, hbZero, hb1, hb⟩ := ArtinHasse.exists_integral_series p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [hbZero, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [wittCharacter, ArtinHasse.coordinateProduct, hf] using ArtinHasse.coordinateProduct_add hbZero (hb n) f hν ξ η

end LinearSystems.Coordinates.WittCoordinates
end

end RationalAbcReading.LocalGeometry
