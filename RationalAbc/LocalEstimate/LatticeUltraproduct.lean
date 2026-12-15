import RationalAbc.LocalEstimate.GeometryLattices
import Mathlib.Data.ENat.Lattice

/-!
# A metric ultraproduct of complete valued lattices

Two families of elements represent the same point when their lattice
distance tends to zero along the ultrafilter. Under an eventual bound on
the total values, the ordinary real ultralimit gives a valuation on the
quotient. Strict increase follows by representing a comparable pair by
a and a ⊔ b, so that its distance is the difference of the values.

The completeness argument is diagonal. P.M95557 converts countably
many eventual conditions into a cutoff at each index. The cutoff may
be infinite. For each fixed n it is eventually at least n. P.M62246 lifts
a monotone sequence to monotone representatives, takes the supremum
below those cutoffs in each component, and shows that the resulting
upper bound realizes the limit of the values. A dual argument handles
decreasing sequences. The earlier valued lattice construction then
supplies the full completeness structure.

P.M97898 records the quotient through a surjective lattice homomorphism
and the valuation formula. Eventually monotone maps with a common bound
on value differences induce an order homomorphism of the ultraproducts.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M95557
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

/-- The convergence lemma below uses an eventual bound. -/
def realUltralimit {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ := limUnder (𝒰 : Filter I) f

theorem tendsto_realUltralimit {I : Type*} (𝒰 : Ultrafilter I) {f : I → ℝ} {C : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), |f i| ≤ C) :
    Tendsto f 𝒰 (𝓝 (realUltralimit 𝒰 f)) := by
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.2 (h.mono fun _ hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨a, ha⟩
section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}

theorem realUltralimit_eq {a : ℝ} (h : Tendsto f 𝒰 (𝓝 a)) : realUltralimit 𝒰 f = a := h.limUnder_eq

theorem realUltralimit_congr (h : f =ᶠ[𝒰] g) : realUltralimit 𝒰 f = realUltralimit 𝒰 g := by simp only [realUltralimit, limUnder, map_congr h]

@[simp] theorem realUltralimit_const (a : ℝ) : realUltralimit 𝒰 (fun _ => a) = a := realUltralimit_eq tendsto_const_nhds
end

private theorem extended_cutoff_aux {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n : ℕ) (_ : ∀ k < n, p k i), (n : ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · have hInitialSegment : ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ Set.Iio n, p k i :=
      (eventually_all_finite (Set.finite_Iio n)).2 fun k _ => hp k
    exact hInitialSegment.mono fun i hi => le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∀ k < n, p k i) => (n : ℕ∞)) n hi le_rfl
  · obtain ⟨n', hn'⟩ := lt_iSup_iff.1 hn
    obtain ⟨hp', hlt⟩ := lt_iSup_iff.1 hn'
    exact hp' n (Nat.cast_lt.1 hlt)

private theorem finite_cutoff_of_countably_incomplete {I : Type*} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (p : ℕ → I → Prop) (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter I), ∀ n ≤ m i, p n i := by
  obtain ⟨s, hs, hempty⟩ := hc
  obtain ⟨m, hm, hmp⟩ := extended_cutoff_aux 𝒰 (fun n i => p n i ∧ i ∈ s n) fun n => (hp n).and (hs n)
  have hfin : ∀ i, m i ≠ ⊤ := fun i htop => by
    have hi : i ∈ ⋂ n, s n := Set.mem_iInter.2 fun n => (hmp i n (htop ▸ ENat.natCast_lt_top n)).2
    rw [hempty] at hi
    exact hi
  lift m to I → ℕ using hfin
  refine ⟨fun i => m i - 1, tendsto_atTop.2 fun n => (hm (n + 1)).mono fun i hi => ?_,
    (hm 1).mono fun i hi n hn => (hmp i n ?_).1⟩
  · have : n + 1 ≤ m i := Nat.cast_le.1 hi
    omega
  · have : 1 ≤ m i := Nat.cast_le.1 hi
    have : n ≤ m i - 1 := hn
    exact Nat.cast_lt.2 (by omega)

theorem finite_cutoff_atTop (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter ℕ), p n i) :
    ∃ m : ℕ → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∀ n ≤ m i, p n i := by
  refine finite_cutoff_of_countably_incomplete 𝒰 ⟨fun n => Set.Ici n, fun n => h (eventually_ge_atTop n), ?_⟩ p hp
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  exact Nat.not_succ_le_self i (Set.mem_iInter.1 hi (i + 1))

theorem extended_cutoff {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := extended_cutoff_aux 𝒰 p hp

end LinearSystems
end

-- Project 11 · P.M62246
section
open Filter Topology
namespace LinearSystems.UltraproductConstruction
open ValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]

def Equivalent (a b : ∀ i, L i) : Prop := Tendsto (fun i => latticeDistance (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem Equivalent.of_bound {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, latticeDistance (a i) (b i) ≤ f i) :
    Equivalent 𝒰 L a b := squeeze_zero (fun _ => valDist_nonneg ..) h hf

theorem Equivalent.of_eventuallyEq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : Equivalent 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, valDist_self])

theorem Equivalent.symm {a b : ∀ i, L i} (h : Equivalent 𝒰 L a b) : Equivalent 𝒰 L b a := .of_bound h fun _ => (valDist_comm ..).le

theorem Equivalent.trans {a b c : ∀ i, L i} (h : Equivalent 𝒰 L a b) (h' : Equivalent 𝒰 L b c) : Equivalent 𝒰 L a c :=
  .of_bound (by simpa using Tendsto.add h h') fun i => distance_triangle _ (b i) _

theorem Equivalent.sup_congr {a a' b b' : ∀ i, L i} (h : Equivalent 𝒰 L a a') (h' : Equivalent 𝒰 L b b') : Equivalent 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : Equivalent 𝒰 L (a ⊔ b) (a' ⊔ b) := .of_bound h fun _ => distance_sup_right ..
  have h₂ : Equivalent 𝒰 L (b ⊔ a') (b' ⊔ a') := .of_bound h' fun _ => distance_sup_right ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem Equivalent.inf_congr {a a' b b' : ∀ i, L i} (h : Equivalent 𝒰 L a a') (h' : Equivalent 𝒰 L b b') : Equivalent 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : Equivalent 𝒰 L (a ⊓ b) (a' ⊓ b) := .of_bound h fun _ => distance_inf_right ..
  have h₂ : Equivalent 𝒰 L (b ⊓ a') (b' ⊓ a') := .of_bound h' fun _ => distance_inf_right ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def distanceSetoid : Setoid (∀ i, L i) := ⟨Equivalent 𝒰 L, fun _ => .of_eventuallyEq (.of_forall fun _ => rfl), .symm, .trans⟩

def MetricQuotient : Type u := Quotient (distanceSetoid 𝒰 L)

variable {L}

def MetricQuotient.mk (a : ∀ i, L i) : MetricQuotient 𝒰 L := Quotient.mk (distanceSetoid 𝒰 L) a

variable {𝒰}

theorem MetricQuotient.mk_surjective : Function.Surjective (MetricQuotient.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem MetricQuotient.mk_eq_mk {a b : ∀ i, L i} : MetricQuotient.mk 𝒰 a = MetricQuotient.mk 𝒰 b ↔ Equivalent 𝒰 L a b := Quotient.eq

instance instMaxMetricQuotient : Max (MetricQuotient 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => Equivalent.sup_congr h h'⟩

instance instMinMetricQuotient : Min (MetricQuotient 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => Equivalent.inf_congr h h'⟩

theorem MetricQuotient.mk_sup (a b : ∀ i, L i) : MetricQuotient.mk 𝒰 (a ⊔ b) = MetricQuotient.mk 𝒰 a ⊔ MetricQuotient.mk 𝒰 b := rfl

theorem MetricQuotient.mk_inf (a b : ∀ i, L i) : MetricQuotient.mk 𝒰 (a ⊓ b) = MetricQuotient.mk 𝒰 a ⊓ MetricQuotient.mk 𝒰 b := rfl

instance instLatticeMetricQuotient : Lattice (MetricQuotient 𝒰 L) :=
  Lattice.mk'
    (MetricQuotient.mk_surjective.forall₂.2 fun a b => congrArg (MetricQuotient.mk 𝒰) (sup_comm a b))
    (MetricQuotient.mk_surjective.forall₃.2 fun a b c => congrArg (MetricQuotient.mk 𝒰) (sup_assoc a b c))
    (MetricQuotient.mk_surjective.forall₂.2 fun a b => congrArg (MetricQuotient.mk 𝒰) (inf_comm a b))
    (MetricQuotient.mk_surjective.forall₃.2 fun a b c => congrArg (MetricQuotient.mk 𝒰) (inf_assoc a b c))
    (MetricQuotient.mk_surjective.forall₂.2 fun _ _ => congrArg (MetricQuotient.mk 𝒰) sup_inf_self)
    (MetricQuotient.mk_surjective.forall₂.2 fun _ _ => congrArg (MetricQuotient.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def MetricQuotient.quotientHom : LatticeHom (∀ i, L i) (MetricQuotient 𝒰 L) := ⟨⟨MetricQuotient.mk 𝒰, MetricQuotient.mk_sup⟩, MetricQuotient.mk_inf⟩

theorem MetricQuotient.mk_monotone : Monotone (MetricQuotient.mk 𝒰 (L := L)) := OrderHomClass.mono (MetricQuotient.quotientHom 𝒰 L)

theorem MetricQuotient.mk_le_of_eventually_le {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    MetricQuotient.mk 𝒰 a ≤ MetricQuotient.mk 𝒰 b :=
  sup_eq_right.1 (MetricQuotient.mk_eq_mk.2 (.of_eventuallyEq (h.mono fun _ hi => sup_eq_right.2 hi)))

instance instBoundedOrderMetricQuotient : BoundedOrder (MetricQuotient 𝒰 L) where
  top := MetricQuotient.mk 𝒰 ⊤
  le_top := MetricQuotient.mk_surjective.forall.2 fun _ => MetricQuotient.mk_monotone le_top
  bot := MetricQuotient.mk 𝒰 ⊥
  bot_le := MetricQuotient.mk_surjective.forall.2 fun _ => MetricQuotient.mk_monotone bot_le

theorem diagonal_upper_bound {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := extended_cutoff 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.isLUB_val_iSup mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (val_mono (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem diagonal_lower_bound {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := extended_cutoff 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteValuedLattice.isGLB_val_iInf anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (val_mono (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem MetricQuotient.monotone_representatives {A : ℕ → MetricQuotient 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, MetricQuotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => MetricQuotient.mk_surjective (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, MetricQuotient.mk_sup, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem MetricQuotient.antitone_representatives {A : ℕ → MetricQuotient 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, MetricQuotient.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => MetricQuotient.mk_surjective (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [MetricQuotient.mk_inf, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalValue (L i) ≤ C)
include hC

theorem tendsto_realUltralimit_val (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (realUltralimit 𝒰 fun i => val (a i))) :=
  tendsto_realUltralimit 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CompleteValuedLattice.val_nonneg _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem Equivalent.realUltralimit_eq {a b : ∀ i, L i} (h : Equivalent 𝒰 L a b) :
    (realUltralimit 𝒰 fun i => val (a i)) = realUltralimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_realUltralimit_val hC a).sub (tendsto_realUltralimit_val hC b)).abs h fun _ => abs_val_sub_le_valDist ..

def MetricQuotient.val : MetricQuotient 𝒰 L → ℝ := Quotient.lift (fun a => realUltralimit 𝒰 fun i => LinearSystems.val (a i)) fun _ _ h => Equivalent.realUltralimit_eq hC h

theorem MetricQuotient.tendsto_val (a : ∀ i, L i) : Tendsto (fun i => LinearSystems.val (a i)) 𝒰 (𝓝 (MetricQuotient.val hC (MetricQuotient.mk 𝒰 a))) :=
  tendsto_realUltralimit_val hC a

theorem MetricQuotient.valuation_sup_add_inf (A B : MetricQuotient 𝒰 L) : MetricQuotient.val hC (A ⊔ B) + MetricQuotient.val hC (A ⊓ B) = MetricQuotient.val hC A + MetricQuotient.val hC B := by
  obtain ⟨a, rfl⟩ := MetricQuotient.mk_surjective A
  obtain ⟨b, rfl⟩ := MetricQuotient.mk_surjective B
  exact tendsto_nhds_unique ((MetricQuotient.tendsto_val hC (a ⊔ b)).add (MetricQuotient.tendsto_val hC (a ⊓ b)))
    (((MetricQuotient.tendsto_val hC a).add (MetricQuotient.tendsto_val hC b)).congr fun i => (ValuedLattice.valuation_sup_add_inf (a i) (b i)).symm)

theorem MetricQuotient.strict : StrictMono (MetricQuotient.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := MetricQuotient.mk_surjective A
  obtain ⟨b, rfl⟩ := MetricQuotient.mk_surjective B
  have hb : MetricQuotient.mk 𝒰 (a ⊔ b) = MetricQuotient.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => latticeDistance (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (MetricQuotient.val hC (MetricQuotient.mk 𝒰 (a ⊔ b)) - MetricQuotient.val hC (MetricQuotient.mk 𝒰 a))) :=
    ((MetricQuotient.tendsto_val hC (a ⊔ b)).sub (MetricQuotient.tendsto_val hC a)).congr fun i => (valDist_of_le le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => valDist_nonneg ..).lt_of_ne fun h => hAB.ne (MetricQuotient.mk_eq_mk.2 ?_))
  rwa [← h] at hd

-- First choose monotone representatives. The diagonal bound has the required limiting value.
theorem MetricQuotient.up (A : ℕ → MetricQuotient 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => MetricQuotient.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => MetricQuotient.val hC (A n)) atTop (𝓝 (MetricQuotient.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := MetricQuotient.monotone_representatives hA
  obtain rfl : A = fun n => MetricQuotient.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hValBound⟩ := diagonal_upper_bound ha (fun n => MetricQuotient.tendsto_val hC (a n)) (le_ciSup hb)
  have hle : ∀ n, MetricQuotient.mk 𝒰 (a n) ≤ MetricQuotient.mk 𝒰 b := fun n => MetricQuotient.mk_le_of_eventually_le (hab n)
  refine ⟨MetricQuotient.mk 𝒰 b, hle, ?_⟩
  suffices h : MetricQuotient.val hC (MetricQuotient.mk 𝒰 b) = ⨆ n, MetricQuotient.val hC (MetricQuotient.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((MetricQuotient.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (MetricQuotient.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (MetricQuotient.tendsto_val hC b) (hValBound k)).trans (add_le_add_right hk.le _)

theorem MetricQuotient.down (A : ℕ → MetricQuotient 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => MetricQuotient.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => MetricQuotient.val hC (A n)) atTop (𝓝 (MetricQuotient.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := MetricQuotient.antitone_representatives hA
  obtain rfl : A = fun n => MetricQuotient.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hValBound⟩ := diagonal_lower_bound ha (fun n => MetricQuotient.tendsto_val hC (a n)) (ciInf_le hb)
  have hle : ∀ n, MetricQuotient.mk 𝒰 b ≤ MetricQuotient.mk 𝒰 (a n) := fun n => MetricQuotient.mk_le_of_eventually_le (hab n)
  refine ⟨MetricQuotient.mk 𝒰 b, hle, ?_⟩
  suffices h : MetricQuotient.val hC (MetricQuotient.mk 𝒰 b) = ⨅ n, MetricQuotient.val hC (MetricQuotient.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((MetricQuotient.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (MetricQuotient.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (MetricQuotient.tendsto_val hC b) (hValBound k))

@[reducible] def MetricQuotient.valuedLattice : ValuedLattice (MetricQuotient 𝒰 L) where
  val := MetricQuotient.val hC
  valuation_sup_add_inf := MetricQuotient.valuation_sup_add_inf hC
  strict := MetricQuotient.strict hC
  up := MetricQuotient.up hC
  down := MetricQuotient.down hC

theorem MetricQuotient.val_bot : MetricQuotient.val hC ⊥ = 0 :=
  realUltralimit_eq (tendsto_const_nhds.congr fun _ => CompleteValuedLattice.val_bot.symm)

@[reducible] def MetricQuotient.completeValuedLattice : CompleteValuedLattice (MetricQuotient 𝒰 L) := @CompleteValuedLattice.toCompleteValued _ _ _ (MetricQuotient.valuedLattice hC) (MetricQuotient.val_bot hC)

end LinearSystems.UltraproductConstruction
end

-- Project 11 · P.M97898
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

/-- A surjective lattice homomorphism that realizes the ultralimit of the values. -/
structure CompleteValuedLattice.Ultraproduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (N : Type u) [CompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  val_cls : ∀ a, val (cls a) = realUltralimit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), totalValue (L i) ≤ C

theorem CompleteValuedLattice.exists_ultraproduct_of_eventually {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalValue (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.Ultraproduct 𝒰 L N) :=
  letI := UltraproductConstruction.MetricQuotient.completeValuedLattice h
  ⟨UltraproductConstruction.MetricQuotient 𝒰 L, this, ⟨⟨UltraproductConstruction.MetricQuotient.quotientHom 𝒰 L, UltraproductConstruction.MetricQuotient.mk_surjective, fun _ => rfl, C, h⟩⟩⟩

theorem CompleteValuedLattice.exists_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ i, totalValue (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.Ultraproduct 𝒰 L N) :=
  CompleteValuedLattice.exists_ultraproduct_of_eventually 𝒰 L C (.of_forall h)
namespace CompleteValuedLattice.Ultraproduct
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.Ultraproduct 𝒰 L N)

theorem tendsto_val (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.val_cls a ▸ UltraproductConstruction.tendsto_realUltralimit_val hC a

theorem tendsto_rel (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.rel (U.cls a) (U.cls b))) := by
  rw [ValuedLattice.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))

theorem tendsto_latticeDistance (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.latticeDistance (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.latticeDistance (U.cls a) (U.cls b))) := by
  simpa only [ValuedLattice.distance_eq_sum] using (U.tendsto_rel a b).add (U.tendsto_rel b a)

theorem cls_le_iff {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => ValuedLattice.relative_zero h ▸ U.tendsto_rel a b,
    fun h => ValuedLattice.le_of_rel_nonpos (tendsto_nhds_unique (U.tendsto_rel a b) h).le⟩

theorem cls_eq_of_eventuallyEq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ValuedLattice.eq_of_valDist_eq_zero (tendsto_nhds_unique (U.tendsto_latticeDistance a b) (UltraproductConstruction.Equivalent.of_eventuallyEq h))

theorem cls_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))

theorem cls_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_totalValue : Tendsto (fun i => totalValue (L i)) 𝒰 (𝓝 (totalValue N)) := by
  have h := U.tendsto_val ⊤
  rwa [U.cls_top] at h

theorem lift_bounded_maps {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.Ultraproduct 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.cls_le_iff.2 (squeeze_zero' (.of_forall fun _ => ValuedLattice.rel_nonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.cls_le_iff.1 hab).const_mul C))
    exact (sub_le_sub_left (ValuedLattice.val_mono (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_val _).sub (U'.tendsto_val _))
    (((U.tendsto_val a).sub (U.tendsto_val (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)

end CompleteValuedLattice.Ultraproduct

end LinearSystems
end

end RationalAbcReading.LocalGeometry
end
