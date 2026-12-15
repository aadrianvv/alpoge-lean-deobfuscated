import RationalAbc.LocalEstimate.TraceProducts
import RationalAbc.LocalEstimate.LatticeFiltrations

/-!
# Subspaces of a subquotient as an interval

Represent a subspace of a/b by its preimage between b and a. For
vectors with ι coordinates the bounds become b^ι and a^ι. A matrix
image has to include the kernel b^ι in this representation. Dually,
the inverse image is cut down by a^ι. On a single coordinate this
gives a value-preserving order isomorphism with the interval [b,a].

This continues the lifting definitions in TraceSpace and TraceLength.
The final identity compares the concrete trace of a filtration with
the intrinsic restriction used in the quotient distance estimates.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section

namespace RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {M : ValuedSpace.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {b a : M.Sub Unit} {h : b ≤ a}

namespace Subquotients
open ValuedSpace

-- Project 11 · P.M21307 · lines 29–33
theorem liftFromQuotient_sup (S T : (M.subquotient b a h).Sub ι) :
    liftFromQuotient (S ⊔ T) = liftFromQuotient S ⊔ liftFromQuotient T :=
  (congrArg (up ι).symm (StrictMeasuredSystem.lift_sup S T)).trans ((up ι).symm.map_sup _ _)

theorem liftFromQuotient_map (t : Matrix κ ι R) (S : (M.subquotient b a h).Sub ι) :
    liftFromQuotient (S.map t : (M.subquotient b a h).Sub κ) =
      (liftFromQuotient S).map t ⊔ b.pow κ := by
  apply (up κ).symm_apply_eq.2
  rw [OrderIso.map_sup, up_map, up_pow, up_liftFromQuotient]
  exact quotientEmbed_map t S

-- Additional helper outside P.M21307, following P.M31633 lines 82–85.
theorem liftFromQuotient_comap (t : Matrix κ ι R) (S : (M.subquotient b a h).Sub κ) :
    liftFromQuotient (S.comap2 t : (M.subquotient b a h).Sub ι) =
      (liftFromQuotient S).comap2 t ⊓ a.pow ι := by
  apply (up ι).symm_apply_eq.2
  rw [OrderIso.map_inf, up_comap, up_pow, up_liftFromQuotient]
  exact quotientEmbed_comap t S

-- Project 11 · P.M21307 · lines 36–43
theorem pow_le_liftFromQuotient (T : (M.subquotient b a h).Sub ι) : b.pow ι ≤ liftFromQuotient T :=
  (up ι).le_iff_le.1 (by rw [up_pow, up_liftFromQuotient]; exact rowProductSubmodule_le_quotientEmbed T)

theorem liftFromQuotient_le_pow (T : (M.subquotient b a h).Sub ι) : liftFromQuotient T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [up_pow, up_liftFromQuotient]; exact quotientEmbed_le_rowProductSubmodule T)

theorem lift_trace_of_between {S : M.Sub ι} (hb : b.pow ι ≤ S) (ha : S ≤ a.pow ι) :
    liftFromQuotient (traceTo h ι S) = S := by
  rw [liftFromQuotient_traceTo, inf_eq_left.2 ha, sup_eq_left.2 hb]

theorem trace_lift (T : (M.subquotient b a h).Sub ι) : traceTo h ι (liftFromQuotient T) = T :=
  liftFromQuotient_injective (lift_trace_of_between (pow_le_liftFromQuotient T) (liftFromQuotient_le_pow T))

-- Project 11 · P.M21307 · lines 45–56
theorem lift_trace_interval (c : Set.Icc b a) : liftFromQuotient (traceTo h Unit c.1) = c.1 :=
  lift_trace_of_between ((pow_unit b).le.trans c.2.1) (c.2.2.trans (pow_unit a).ge)

theorem trace_interval_le_iff {c d : Set.Icc b a} : traceTo h Unit c.1 ≤ traceTo h Unit d.1 ↔ c ≤ d := by
  rw [← liftFromQuotient_le_iff, lift_trace_interval, lift_trace_interval, Subtype.coe_le_coe]

def intervalTrace (h : b ≤ a) : Set.Icc b a ≃o (M.subquotient b a h).Sub Unit where
  toFun c := traceTo h Unit c.1
  invFun T := ⟨liftFromQuotient T, (pow_unit b).ge.trans (pow_le_liftFromQuotient T),
    (liftFromQuotient_le_pow T).trans (pow_unit a).le⟩
  left_inv c := Subtype.ext (lift_trace_interval c)
  right_inv := trace_lift
  map_rel_iff' := trace_interval_le_iff

-- Project 11 · P.M21307 · lines 58–65
theorem val_intervalTrace [Fact (b ≤ a)] (c : Set.Icc b a) : val (intervalTrace h c) = val c := by
  refine (length_traceTo h c.1).trans ?_
  rw [pow_unit, pow_unit, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl

theorem intervalTrace_projection [Fact (b ≤ a)] (S : M.Sub Unit) :
    intervalTrace h (LatticeFiltration.intervalProjection b a S) = traceTo h Unit S := by
  refine liftFromQuotient_injective ((liftFromQuotient_traceTo (h := h) (S ⊓ a ⊔ b)).trans ?_)
  rw [liftFromQuotient_traceTo, pow_unit, pow_unit, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

end Subquotients

namespace ValuedSpace

-- Project 11 · P.M24813 · lines 184–190, 199–200
theorem traceTo_val_sub_le (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (traceTo h Unit S) - val (traceTo h Unit T) ≤ 1 * (val S - val T) := by
  have upper := ValuedLattice.rel_inf_le S T (a.pow Unit)
  have lower : subspaceLength (T ⊓ b.pow Unit) ≤ subspaceLength (S ⊓ b.pow Unit) :=
    ValuedLattice.val_mono (inf_le_inf_right _ l)
  rw [ValuedLattice.rel, ValuedLattice.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at upper
  simp only [val_eq_dim, length_traceTo] at upper ⊢
  linarith

def traceFiltration (h : b ≤ a) (x : LatticeFiltration (M.Sub Unit)) :
    LatticeFiltration ((M.subquotient b a h).Sub Unit) :=
  LatticeFiltration.mapBounded (traceTo h Unit) 1 (traceTo_val_sub_le h) (traceTo_top h Unit) (traceTo_bot h Unit) x

end ValuedSpace

namespace Subquotients
open ValuedSpace LatticeFiltration

-- Project 11 · P.M21307 · lines 67–69
theorem traceFiltration_eq [Fact (b ≤ a)] (x : LatticeFiltration (M.Sub Unit)) :
    traceFiltration h x =
      mapPreserving ⟨intervalTrace h, (intervalTrace h).monotone⟩ val_intervalTrace (intervalTrace h).map_top
        (restrictInterval b a x) :=
  LatticeFiltration.ext (funext fun c => (intervalTrace_projection (h := h) (x.step c)).symm)

end Subquotients
end RationalAbcReading.LocalGeometry.LinearSystems
