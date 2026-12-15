import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
Comparison only. Each marked block is a literal project-03 archive slice
checked by verify_archive.py. The enclosing imports, section scopes and
post-grouping theorem interfaces reconstruct the original local context.
Only in the single-branch comparisons is the other case closed using the
explicit case hypothesis.
-/

noncomputable section

namespace w439130.v447140.v804606

open NumberField Polynomial

section HeightAndExponentialBounds

-- ARCHIVE BEGIN M47247:10-21
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w467041 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def w369295 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def w126728 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, w467041 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, w369295 v x

def v818239 (x : Fin n → K) : ℝ := Real.log (w126728 x) / (Module.finrank ℚ K : ℝ)

def w819823 (l : Fin n → K) : ℝ := v818239 (Fin.cons 1 l : Fin (n + 1) → K)
-- ARCHIVE END

-- ARCHIVE BEGIN M44426:86-96
def w561748 (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  w819823 α + ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j)

def w792472 (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def w339044 (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    w792472 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + w561748 e α P + Real.log |(discr K : ℝ)|)
-- ARCHIVE END

-- ARCHIVE BEGIN M44426:99-99
def w955737 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, w339044 n e d (A n e d)
-- ARCHIVE END

end HeightAndExponentialBounds

-- ARCHIVE BEGIN M44426:139-141
def w548476 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + w819823 α)
-- ARCHIVE END

-- ARCHIVE BEGIN M44426:144-144
def w937905 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, w548476 n d (C n d)
-- ARCHIVE END

-- ARCHIVE BEGIN M37901:68-68
def w026530 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)
-- ARCHIVE END

-- ARCHIVE BEGIN M40951:17-21
def w321188 {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def w091271 {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R
-- ARCHIVE END

-- ARCHIVE BEGIN M40951:26-43
def w558593 (N : ℕ) : ℕ := (w026530 N.factorial).factorial

def w620534 (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def w103718 (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def w014511 (N M : ℕ) : ℕ :=
  w103718 N M (w558593 N) (w620534 N M)

def w650601 (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def w939136 (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def w822122 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  w650601 A N * (1 + w558593 N * (M + 1) + N * w014511 N M +
    w939136 C N * (M + 2)) + w014511 N M + 1
-- ARCHIVE END

-- ARCHIVE BEGIN M75280:73-79
def w160102 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, w091271 R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def w115898 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, w091271 R (x j)) → w819823 x ≤ Real.log R
-- ARCHIVE END

-- ARCHIVE BEGIN M97121:10-49
private theorem w640553 {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) (h0 : x ≠ 0) : ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h => h0 (congrArg (fun y : 𝓞 K => (y : K)) h)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases h : ∀ ⦃z⦄, z ≠ w₀ → z a < 1
  · exact ⟨w₀.embedding, by
      rw [InfinitePlace.norm_embedding_eq]; exact InfinitePlace.one_le_of_lt_one ha h⟩
  · push Not at h
    obtain ⟨z, -, hz⟩ := h
    exact ⟨z.embedding, by rw [InfinitePlace.norm_embedding_eq]; exact hz⟩

theorem w708533 : w160102 := by
  intro K _ _ R Q hQ hR hcoeff k hk
  have hlead : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  obtain ⟨σ, hσ⟩ :=
    w640553 (x := Q.leadingCoeff) (hcoeff Q.natDegree).1 hlead
  set P : ℂ[X] := Q.map σ with w799076
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hQ
  have w432456 : P.IsRoot (k : ℂ) := by
    rw [IsRoot.def, show (k : ℂ) = σ (k : K) by simp, w799076, eval_map_apply, hk, map_zero]
  have hlt := w432456.norm_lt_cauchyBound hP
  have hbound : (cauchyBound P : ℝ) ≤ R + 1 := by
    have w221876 : (0 : ℝ) ≤ R := by linarith
    have hsup : (((Finset.range P.natDegree).sup (‖P.coeff ·‖₊) : NNReal) : ℝ) ≤ R := by
      have hle : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ R.toNNReal := by
        refine Finset.sup_le fun i _ => ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ w221876, coe_nnnorm, w799076, coeff_map]
        exact (hcoeff i).2 σ
      calc _ ≤ (R.toNNReal : ℝ) := by exact_mod_cast hle
        _ = R := Real.coe_toNNReal _ w221876
    have hl : (1 : ℝ) ≤ (‖P.leadingCoeff‖₊ : ℝ) := by
      rw [coe_nnnorm, w799076, leadingCoeff_map]; exact hσ
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
    gcongr
    exact (div_le_self (NNReal.coe_nonneg _) hl).trans hsup
  have hk' : ‖(k : ℂ)‖ < cauchyBound P := by
    rw [← coe_nnnorm]; exact NNReal.coe_lt_coe.mpr hlt
  rw [Complex.norm_intCast] at hk'
  exact hk'.le.trans hbound
-- ARCHIVE END

-- ARCHIVE BEGIN M55551:10-68
private theorem w439816 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem w343847 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : w819823 x ≤ Real.log B := by
  classical
  unfold w819823 v818239
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have w179759 : ∀ v : FinitePlace K, w369295 v y = 1 := by
    intro v
    unfold w369295
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have w886314 : ∀ w : InfinitePlace K, 1 ≤ w467041 w y ∧ w467041 w y ≤ B := by
    intro w
    unfold w467041
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, w369295 v y) = 1 := by
    simp only [w179759, finprod_one]
  have hrel : w126728 y ≤ B ^ Module.finrank ℚ K := by
    unfold w126728
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ w467041 w y := fun w => by linarith [(w886314 w).1]
    gcongr with w hw <;>
      first | exact (w886314 w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have w188747 : 0 < w126728 y := by
    unfold w126728
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(w886314 w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (w126728 y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log w188747 hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem w275519 : w115898 := by
  intro K _ _ n R x hR hx
  refine w343847 x (fun v i => w439816 v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding
-- ARCHIVE END

-- ARCHIVE BEGIN M28172:18-23
private theorem w633393 (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))
-- ARCHIVE END

/-- The source's all-zero branch, in its post-grouping context. -/
theorem archivedAllEvaluationsVanishContradictsLateIndex
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (K : Type) [Field K] [NumberField K]
    (N M n' : ℕ) (Q : Fin n' → K[X])
    (hpos : 0 < n') (w307765 : ∀ s, Q s ≠ 0)
    (w820559 : (1 : ℝ) ≤ w014511 N M)
    (hQb : ∀ s j, w091271 (w014511 N M) ((Q s).coeff j))
    (m : ℕ) (hm : w822122 A C N M < m)
    (allZero : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0) : False := by
  let hInt : w160102 := w708533
-- ARCHIVE BEGIN M28172:46-54
  have w944736 : (w822122 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold w822122 at w944736
  push_cast at w944736
  by_cases w264725 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (w014511 N M) (Q ⟨0, hpos⟩) (w307765 _) w820559 (hQb _) m (w264725 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) := by positivity
    linarith
-- ARCHIVE END
  · exact w264725 allZero

/-- The source's nonzero branch, in its post-grouping context. -/
theorem archivedNonzeroEvaluationContradictsLateZero
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hH : w115898) (hA : w955737 A) (hC : w937905 C)
    (K : Type) [Field K] [NumberField K]
    (N M n n' : ℕ) (α : Fin n → K) (β : Fin n' → K) (Q : Fin n' → K[X])
    (hd : Module.finrank ℚ K ≤ N.factorial)
    (hn : n ≤ N) (hn' : n' ≤ n)
    (hβ : w792472 β)
    (hα : ∀ i, w091271 (M + 1) (α i))
    (hgen : IntermediateField.adjoin ℚ (Set.range α) = ⊤)
    (w308868 : ∀ s, (Q s).natDegree < N)
    (w480332 : ∀ s, w091271 (((M + 1) ^ w558593 N : ℕ) : ℝ) (β s))
    (w820559 : (1 : ℝ) ≤ w014511 N M)
    (hQb : ∀ s j, w091271 (w014511 N M) ((Q s).coeff j))
    (m : ℕ) (hm : w822122 A C N M < m)
    (hz : w321188 β Q m = 0)
    (someEvaluationNonzero : ∃ s, (Q s).eval ((m : ℤ) : K) ≠ 0) : False := by
-- ARCHIVE BEGIN M28172:46-49
  have w944736 : (w822122 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold w822122 at w944736
  push_cast at w944736
  by_cases w264725 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
-- ARCHIVE END
  · obtain ⟨i, nonzero⟩ := someEvaluationNonzero
    exact nonzero (w264725 i)
-- ARCHIVE BEGIN M28172:55-86
  · push Not at w264725
    have hb := hA n' N _ K rfl β Q hβ (fun i => (w308868 i).le) m
      (by simpa [w321188] using hz) w264725
    have w463900 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : w819823 β ≤ w558593 N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) w480332).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (w463900 _ (by positivity)) (by positivity)
    have h2 : ∑ i, w819823 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (w014511 N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (w014511 N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ w820559 fun j => hQb i j).trans (w463900 _ (by linarith))
        _ = n' * (w014511 N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ w939136 C N * (M + 2 : ℝ) := by
      have hα' : w819823 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (w463900 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ w939136 C N := by
        exact_mod_cast w633393 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ w650601 A N := by
      exact_mod_cast w633393 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + w561748 N β Q + Real.log |(discr K : ℝ)|) ≤
        (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold w561748; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith
-- ARCHIVE END

/-- Both original branches, with the original root and height proofs supplied. -/
theorem archivedLateZeroImpossibleForNonemptyGroupedForm
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hA : w955737 A) (hC : w937905 C)
    (K : Type) [Field K] [NumberField K]
    (N M n n' : ℕ) (α : Fin n → K) (β : Fin n' → K) (Q : Fin n' → K[X])
    (hd : Module.finrank ℚ K ≤ N.factorial)
    (hn : n ≤ N) (hn' : n' ≤ n)
    (hβ : w792472 β)
    (hα : ∀ i, w091271 (M + 1) (α i))
    (hgen : IntermediateField.adjoin ℚ (Set.range α) = ⊤)
    (hpos : 0 < n') (w307765 : ∀ s, Q s ≠ 0)
    (w308868 : ∀ s, (Q s).natDegree < N)
    (w480332 : ∀ s, w091271 (((M + 1) ^ w558593 N : ℕ) : ℝ) (β s))
    (w820559 : (1 : ℝ) ≤ w014511 N M)
    (hQb : ∀ s j, w091271 (w014511 N M) ((Q s).coeff j))
    (m : ℕ) (hm : w822122 A C N M < m)
    (hz : w321188 β Q m = 0) : False := by
  let hInt : w160102 := w708533
  let hH : w115898 := w275519
-- ARCHIVE BEGIN M28172:46-86
  have w944736 : (w822122 A C N M : ℝ) < m := by exact_mod_cast hm
  unfold w822122 at w944736
  push_cast at w944736
  by_cases w264725 : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (w014511 N M) (Q ⟨0, hpos⟩) (w307765 _) w820559 (hQb _) m (w264725 _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) := by positivity
    linarith
  · push Not at w264725
    have hb := hA n' N _ K rfl β Q hβ (fun i => (w308868 i).le) m
      (by simpa [w321188] using hz) w264725
    have w463900 : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : w819823 β ≤ w558593 N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) w480332).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (w463900 _ (by positivity)) (by positivity)
    have h2 : ∑ i, w819823 (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (w014511 N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (w014511 N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ w820559 fun j => hQb i j).trans (w463900 _ (by linarith))
        _ = n' * (w014511 N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ w939136 C N * (M + 2 : ℝ) := by
      have hα' : w819823 α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (w463900 _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ w939136 C N := by
        exact_mod_cast w633393 C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ w650601 A N := by
      exact_mod_cast w633393 (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + w561748 N β Q + Real.log |(discr K : ℝ)|) ≤
        (w650601 A N : ℝ) * (1 + w558593 N * (M + 1) + N * w014511 N M +
      w939136 C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold w561748; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith
-- ARCHIVE END

end w439130.v447140.v804606
