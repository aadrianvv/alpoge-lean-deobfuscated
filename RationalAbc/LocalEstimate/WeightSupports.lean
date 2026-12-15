import RationalAbc.LocalEstimate.RelativeDuality
import RationalAbc.LocalEstimate.WittLiftData

/-!
# Why nonlinear contributions move to higher levels

Project 11, P.M67256 and P.M59360. Reading of Alpöge–Anonymous–Claude.
DegreeSpaces.G S collects elements supported on weights allowed by S.
Multiplication adds weights. For a product of polynomials with constant
term one, subtracting the separate nonconstant contributions leaves only
terms using nonconstant coefficients from at least two factors.

Fix a slot l and a level j. One copy of (l,j) has slot weight 1/p^j.
Any monomial with those same slot weights uses only slot l and only
levels at least j. If its total degree is at least two, some level must
exceed j. Hence its level moment (the sum of each level times its weight)
strictly increases. This is the strict step in the triangular expansion.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry

section
namespace LinearSystems.Coordinates.WittCoordinates.WeightSums
open MvPolynomial

structure DegreeSpaces (K A W : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G : (W → Prop) → Submodule K A
  mono : ∀ {S S' : W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one : ∀ {S : W → Prop}, S 0 → 1 ∈ G S
  mul : ∀ {S S' S'' : W → Prop}, (∀ w w', S w → S' w' → S'' (w + w')) → ∀ {x y : A}, x ∈ G S → y ∈ G S' →
    x * y ∈ G S''

variable {K A W : Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]

structure AdditiveRelation {M W : Type} [AddCommMonoid M] [AddCommMonoid W] (R : M → W → Prop) : Prop where
  zero : R 0 0
  add : ∀ a b w w', R a w → R b w' → R (a + b) (w + w')

theorem additive_eq : AdditiveRelation fun a w : W => w = a := ⟨rfl, fun _ _ _ _ h h' => by rw [h, h']⟩

namespace DegreeSpaces
variable (F : DegreeSpaces K A W) {M : Type} [AddCommMonoid M] {R : M → W → Prop}

def comap {W' : Type} [AddCommMonoid W'] (φ : W' →+ W) : DegreeSpaces K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono fun _ ⟨s, hs, e⟩ => ⟨s, h s hs, e⟩
  one h := F.one ⟨0, h, (map_zero φ).symm⟩
  mul h _ _ := F.mul fun _ _ ⟨s, hs, e⟩ ⟨s', hs', e'⟩ => ⟨s + s', h s s' hs hs', by rw [e, e', map_add]⟩

theorem prod_mem (hR : AdditiveRelation R) {α : Type} (s : Finset α) {a : α → M} {x : α → A}
    (h : ∀ i ∈ s, x i ∈ F.G (R (a i))) : ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one hR.zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul (hR.add _ _) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow_mem (hR : AdditiveRelation R) {a : M} {x : A} (h : x ∈ F.G (R a)) (n : ℕ) : x ^ n ∈ F.G (R (n • a)) := by
  simpa using F.prod_mem hR (Finset.range n) (a := fun _ => a) (x := fun _ => x) fun _ _ => h

theorem natCast_mul_mem {S : W → Prop} {x : A} (h : x ∈ F.G S) (z : ℕ) : (z : A) * x ∈ F.G S := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem h z

theorem prod_mem_univ {α : Type} (s : Finset α) {x : α → A} (h : ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  F.prod_mem (R := fun (_ : ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ s (a := fun _ => 0) h

theorem pow_mem_univ {x : A} (h : x ∈ F.G fun _ => True) (n : ℕ) : x ^ n ∈ F.G fun _ => True :=
  F.pow_mem (R := fun (_ : ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ (a := 0) h n

theorem prod_sub_one_mem {S : W → Prop} (hS : ∀ w w', S w → S (w + w')) {α : Type} (s : Finset α) {x : α → A}
    (h : ∀ i ∈ s, x i - 1 ∈ F.G S) : ∏ i ∈ s, x i - 1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y - 1 ∈ F.G S) (fun y y' hy hy' => ?_) (by simp) h
  have : y * y' - 1 = (y - 1) * (y' - 1) + (y - 1) + (y' - 1) := by ring
  rw [this]
  exact add_mem (add_mem (F.mul (fun w w' hw _ => hS w w' hw) hy hy') hy) hy'

theorem prod_sub_prod_mem {R' : M → W → Prop} (hR : AdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {α : Type} (s : Finset α) {a : α → M}
    {x y : α → A} (hy : ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy : ∀ i ∈ s, x i - y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  classical
  have hx : ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j =
        (x i - y i) * ∏ j ∈ s, x j + (∏ j ∈ s, x j - ∏ j ∈ s, y j) * y i := by ring
    rw [this]
    refine add_mem (F.mul (hR' _ _) (hxy i hm) (F.prod_mem hR s fun j hj => hx j (hs j hj))) ?_
    rw [add_comm (a i)]
    exact F.mul (hR' _ _) (ih (fun j hj => hy j (hs j hj)) (fun j hj => hxy j (hs j hj))
      fun j hj => hx j (hs j hj)) (hy i hm)

theorem pow_sub_pow_mem {R' : M → W → Prop} (hR : AdditiveRelation R) (hle : ∀ a w, R' a w → R a w)
    (hR' : ∀ a b w w', R' a w → R b w' → R' (a + b) (w + w')) {a : M} {x y : A} (hy : y ∈ F.G (R a))
    (hxy : x - y ∈ F.G (R' a)) (n : ℕ) : x ^ n - y ^ n ∈ F.G (R' (n • a)) := by
  simpa using F.prod_sub_prod_mem hR hle hR' (Finset.range n) (a := fun _ => a) (x := fun _ => x) (y := fun _ => y)
    (fun _ _ => hy) fun _ _ => hxy

variable {σ : Type} {P P' : (σ →₀ ℕ) → W → Prop}

def Supports (P : (σ →₀ ℕ) → W → Prop) (Q : MvPolynomial σ A) : Prop := ∀ I, Q.coeff I ∈ F.G (P I)

variable {F}

theorem Supports.mul (hP : AdditiveRelation P) {Q Q' : MvPolynomial σ A} (h : F.Supports P Q) (h' : F.Supports P Q') :
    F.Supports P (Q * Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)

theorem supports_one (hP : AdditiveRelation P) : F.Supports P 1 := fun I => by
  classical
  rw [coeff_one]
  split_ifs with h
  · exact h ▸ F.one hP.zero
  · exact zero_mem _

theorem Supports.prod (hP : AdditiveRelation P) {α : Type} (s : Finset α) {Q : α → MvPolynomial σ A}
    (h : ∀ i ∈ s, F.Supports P (Q i)) : F.Supports P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.Supports P) (fun _ _ => Supports.mul hP) (supports_one hP) h

theorem Supports.coeff_mul_sub_mem (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w'))
    {Q Q' : MvPolynomial σ A} (h : F.Supports P Q) (h' : F.Supports P Q') (h0 : constantCoeff Q = 1)
    (hConstRight : constantCoeff Q' = 1) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    (Q * Q').coeff I - (Q.coeff I + Q'.coeff I) ∈ F.G (P' I) := by
  classical
  have hDistinct : ((I, 0) : (σ →₀ ℕ) × (σ →₀ ℕ)) ≠ (0, I) := fun e => hI (Prod.ext_iff.1 e).1
  have hsub : ({(I, 0), (0, I)} : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) ⊆
      Finset.HasAntidiagonal.antidiagonal I := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp
  rw [constantCoeff_eq] at h0 hConstRight
  rw [coeff_mul, ← Finset.sum_sdiff hsub, Finset.sum_pair hDistinct]
  simp only [h0, hConstRight, mul_one, one_mul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun q hq => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
  have he := Finset.HasAntidiagonal.mem_antidiagonal.1 h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  rw [← he]
  refine F.mul (fun w w' => hP' _ _ w w' (fun e => h2.2 ?_) fun e => h2.1 ?_) (h _) (h' _)
  · exact Prod.ext e (by simpa [e] using he)
  · exact Prod.ext (by simpa [e] using he) e

theorem Supports.coeff_prod_sub_mem (hP : AdditiveRelation P)
    (hP' : ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I + J) (w + w')) {α : Type} (s : Finset α)
    {Q : α → MvPolynomial σ A} (h : ∀ i ∈ s, F.Supports P (Q i)) (h0 : ∀ i ∈ s, constantCoeff (Q i) = 1)
    {I : σ →₀ ℕ} (hI : I ≠ 0) : (∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, hI.symm]
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := Supports.coeff_mul_sub_mem hP' (h i hm) (Supports.prod hP s fun j hj => h j (hs j hj)) (h0 i hm)
      (by rw [map_prod]; exact Finset.prod_eq_one fun j hj => h0 j (hs j hj)) hI
    have h2 := ih (fun j hj => h j (hs j hj)) fun j hj => h0 j (hs j hj)
    convert add_mem h1 h2 using 1
    ring

end DegreeSpaces

end LinearSystems.Coordinates.WittCoordinates.WeightSums
end

-- P.M59360. The three identities at lines 17, 22 and 28 are in RelativeDuality.
section
namespace LinearSystems.Coordinates.WittCoordinates.WeightSums

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem prime_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem one_lt_prime : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt


omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem levelMoment_add (s s' : WittMultiIndex dep) : levelMoment p (s + s') = levelMoment p s + levelMoment p s' := map_add _ _ _


omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_singleton (l l' : ι) : indicatorWeight {l} l' = if l' = l then 1 else 0 := by simp [indicatorWeight]

omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_nonneg (l l' : ι) : 0 ≤ indicatorWeight {l} l' := by
  rw [indicatorWeight_singleton]
  split_ifs <;> norm_num

theorem unitWeight_le_of_mem {s : WittMultiIndex dep} {β : Coordinate dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ dualIndexWeight p (indicatorWeight {β.1.1}) s := by
  have hp := prime_pos (p := p)
  rw [dualIndexWeight, real_weight_eq_sum]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : Coordinate dep => s γ * (indicatorWeight {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (indicatorWeight_nonneg _ _) (by positivity))) (Finset.mem_univ β))
  rw [indicatorWeight_singleton, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def HasWeights (u : ι → ℕ) (s : WittMultiIndex dep) : Prop := ∀ l, dualIndexWeight p (indicatorWeight {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def NonlinearWeights (u : ι → ℕ) (s : WittMultiIndex dep) : Prop := HasWeights p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem additive_hasWeights : AdditiveRelation (HasWeights p (dep := dep)) where
  zero l := by simp [dualIndexWeight]
  add u u' s s' h h' l := by
    rw [dualWeight_add, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem HasWeights.degree_pos {u : ι → ℕ} {s : WittMultiIndex dep} (h : HasWeights p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := prime_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [dualIndexWeight] at h1

omit [Fintype ι] in
theorem nonlinear_of_add (u u' : ι → ℕ) (s s' : WittMultiIndex dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : HasWeights p u s) (h' : HasWeights p u' s') :
    NonlinearWeights p (u + u') (s + s') :=
  ⟨additive_hasWeights.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.degree_pos hu) (h'.degree_pos hu')⟩

omit [Fintype ι] in
theorem hasWeights_single (β : Coordinate dep) {k : ℕ} (hk : k ≤ β.1.2) :
    HasWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := prime_pos (p := p)
  intro l
  rw [dualWeight_single, indicatorWeight_singleton]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def MomentLE (a s : WittMultiIndex dep) : Prop := (∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) a) ∧ levelMoment p a ≤ levelMoment p s

variable (p) in
def MomentLT (a s : WittMultiIndex dep) : Prop := (∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) a) ∧ levelMoment p a < levelMoment p s

omit [Fact p.Prime] [Fintype ι] in
theorem additive_momentLE : AdditiveRelation (MomentLE p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [dualWeight_add, dualWeight_add, h.1, h'.1], by
    rw [levelMoment_add, levelMoment_add]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem momentLT_add_momentLE (a b s s' : WittMultiIndex dep) (h : MomentLT p a s) (h' : MomentLE p b s') : MomentLT p (a + b) (s + s') :=
  ⟨fun l => by rw [dualWeight_add, dualWeight_add, h.1, h'.1], by
    rw [levelMoment_add, levelMoment_add]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem NonlinearWeights.momentLT_single {β : Coordinate dep} {s : WittMultiIndex dep} (h : NonlinearWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    MomentLT p (Finsupp.single β 1) s := by
  have hp := prime_pos (p := p)
  have hWeights : ∀ l, dualIndexWeight p (indicatorWeight {l}) s = dualIndexWeight p (indicatorWeight {l}) (Finsupp.single β 1) := fun l => by
    have := hasWeights_single (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : dualIndexWeight p (indicatorWeight {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hWeights, dualWeight_single, indicatorWeight_singleton, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hSupport : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := unitWeight_le_of_mem (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra hDistinct
      rw [hWeights, dualWeight_single, indicatorWeight_singleton, ite_eq_right (Ne.symm hDistinct), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ one_lt_prime] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hSupport γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hSupport γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, dualWeight_single, indicatorWeight_singleton, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨hWeights, ?_⟩
  have e : levelMoment p (Finsupp.single β 1) = β.1.2 * dualIndexWeight p (indicatorWeight {β.1.1}) s := by
    rw [hβ, levelMoment, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : Coordinate dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (indicatorWeight {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [indicatorWeight_singleton, ite_eq_left (hSupport γ hγ).1]
    ring
  rw [e, dualIndexWeight, levelMoment, real_weight_eq_sum, real_weight_eq_sum, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hSupport γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem HasWeights.prime_le_shiftedWeight {l : ι} {n : ℕ} {s : WittMultiIndex dep} (h : HasWeights p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_pos (p := p)
  have h1 : (p : ℝ) ≤ dualIndexWeight p (indicatorWeight {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [dualIndexWeight, real_weight_eq_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, indicatorWeight_singleton]
  gcongr
  split_ifs <;> norm_num

theorem prime_geometric_sum_le (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end LinearSystems.Coordinates.WittCoordinates.WeightSums
end

end RationalAbcReading.LocalGeometry
