module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Project 01 · P.M35981:6–100 (adapted).

The even part is within a fixed error of the quadratic dyadic limit.
The odd part has only linear growth along integer multiples and hence
does not contribute to the quadratic limit along all multiples.
-/

set_option autoImplicit false

namespace CanonicalHeightFromDefectTeaching

open Filter Topology

variable {T : Type} [AddCommGroup T]

private def parallelogramDefect (f : T → ℝ) (a b : T) : ℝ :=
  f (a + b) + f (a - b) - 2 * f a - 2 * f b

private def sourceDefect (h : T → ℝ) (a b : T) : ℝ :=
  h (a + b) + h (a - b) - 2 * h a - h b - h (-b)

private noncomputable def evenPart (h : T → ℝ) (a : T) : ℝ := (h a + h (-a)) / 2
private noncomputable def oddPart (h : T → ℝ) (a : T) : ℝ := (h a - h (-a)) / 2

-- project-01 · P.M35981 · lines 8–17 · average of opposite defects
private theorem evenDefectEq (h : T → ℝ) (a b : T) :
    parallelogramDefect (evenPart h) a b = (sourceDefect h a b + sourceDefect h (-a) (-b)) / 2 := by
  simp only [parallelogramDefect, evenPart, sourceDefect, neg_add, neg_sub_neg, neg_neg, neg_sub]
  ring

-- project-01 · P.M35981 · lines 24–32 · the odd midpoint errors add
private theorem oddAddErrorEq (h : T → ℝ) (a b : T) :
    oddPart h (a + b) - oddPart h a - oddPart h b =
      (sourceDefect h a b - sourceDefect h (-a) (-b) +
        (sourceDefect h b a - sourceDefect h (-b) (-a))) / 4 := by
  simp only [oddPart, sourceDefect, neg_add, neg_sub_neg, neg_neg]
  rw [add_comm b a, add_comm (-b) (-a), ← neg_sub b a]
  ring

-- project-01 · P.M35981 · lines 18–23, 42–67 · reusable dyadic part
/-- A uniformly bounded symmetric parallelogram defect gives a uniformly close exact one. -/
private theorem dyadicQuadraticApproximation (f : T → ℝ) (C : ℝ)
    (defectBound : ∀ a b, |parallelogramDefect f a b| ≤ C) :
    ∃ q : T → ℝ, (∀ a b, parallelogramDefect q a b = 0) ∧ ∀ a, |f a - q a| ≤ C / 2 := by
  have zeroBound : |f 0| ≤ C / 2 := by
    have atZero := abs_le.mp (defectBound 0 0)
    simp only [parallelogramDefect, add_zero, sub_zero] at atZero
    exact abs_le.mpr ⟨by linarith [atZero.2], by linarith [atZero.1]⟩
  have doublingBound (a : T) : |f (a + a) - 4 * f a| ≤ 3 * C / 2 := by
    calc
      |f (a + a) - 4 * f a| = |parallelogramDefect f a a - f 0| := by
        congr 1
        simp only [parallelogramDefect, sub_self]
        ring
      _ ≤ |parallelogramDefect f a a| + |f 0| := by simpa using abs_sub_le (parallelogramDefect f a a) 0 (f 0)
      _ ≤ 3 * C / 2 := by linarith [defectBound a a]
  let sample (a : T) (k : ℕ) := f (2 ^ k • a) * (1 / 4) ^ k
  have stepBound (a : T) (k : ℕ) : dist (sample a k) (sample a (k + 1)) ≤ 3 * C / 8 * (1 / 4) ^ k := by
    have step :
        sample a k - sample a (k + 1) =
          -(f (2 ^ k • a + 2 ^ k • a) - 4 * f (2 ^ k • a)) / 4 * (1 / 4) ^ k := by
      simp only [sample]
      rw [pow_succ 2, mul_two, add_nsmul, pow_succ]
      ring
    rw [Real.dist_eq, step, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k)]
    calc
      |f (2 ^ k • a + 2 ^ k • a) - 4 * f (2 ^ k • a)| / 4 * (1 / 4) ^ k
          ≤ (3 * C / 2) / 4 * (1 / 4) ^ k :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (doublingBound _) (by norm_num)) (by positivity)
      _ = 3 * C / 8 * (1 / 4) ^ k := by ring
  choose q limit using fun a =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 4) _ (by norm_num) (stepBound a))
  have proximity (a : T) : |f a - q a| ≤ C / 2 := by
    have tail := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) _ (by norm_num) (stepBound a) (limit a)
    simp only [sample, pow_zero, one_smul, mul_one, Real.dist_eq] at tail
    exact tail.trans_eq (by ring)
  refine ⟨q, fun a b => ?_, proximity⟩
  have sampleDefect (k : ℕ) :
      parallelogramDefect (fun x => sample x k) a b =
        parallelogramDefect f (2 ^ k • a) (2 ^ k • b) * (1 / 4) ^ k := by
    simp only [parallelogramDefect, sample, smul_add, smul_sub]
    ring
  have absLimit : Tendsto (fun k => |parallelogramDefect (fun x => sample x k) a b|) atTop
      (𝓝 |parallelogramDefect q a b|) :=
    ((((limit (a + b)).add (limit (a - b))).sub ((limit a).const_mul 2)).sub
      ((limit b).const_mul 2)).abs
  have vanishingBound := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).const_mul C
  have atLimit := le_of_tendsto_of_tendsto' absLimit vanishingBound fun k => by
    rw [sampleDefect k, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ k)]
    exact mul_le_mul_of_nonneg_right (defectBound _ _) (by positivity)
  rw [mul_zero] at atLimit
  exact abs_nonpos_iff.mp atLimit

-- project-01 · P.M35981 · lines 33–41 · retain only linear odd growth
private theorem oddMultipleBound (h : T → ℝ) (C : ℝ)
    (almostAdd : ∀ a b, |oddPart h (a + b) - oddPart h a - oddPart h b| ≤ C)
    (a : T) (n : ℕ) : |oddPart h (n • a)| ≤ n * (|oddPart h a| + C) := by
  induction n with
  | zero => simp [oddPart]
  | succ n ih =>
    rw [succ_nsmul]
    calc
      |oddPart h (n • a + a)| ≤ |oddPart h (n • a + a) - oddPart h (n • a) - oddPart h a| +
          (|oddPart h (n • a)| + |oddPart h a|) := by
        have reconstruction : oddPart h (n • a + a) =
            (oddPart h (n • a + a) - oddPart h (n • a) - oddPart h a) +
            (oddPart h (n • a) + oddPart h a) := by ring
        calc
          |oddPart h (n • a + a)| =
              |(oddPart h (n • a + a) - oddPart h (n • a) - oddPart h a) +
                (oddPart h (n • a) + oddPart h a)| := congrArg (fun x : ℝ => |x|) reconstruction
          _ ≤ |oddPart h (n • a + a) - oddPart h (n • a) - oddPart h a| +
              |oddPart h (n • a) + oddPart h a| := abs_add_le _ _
          _ ≤ _ := add_le_add le_rfl (abs_add_le _ _)
      _ ≤ C + (n * (|oddPart h a| + C) + |oddPart h a|) := add_le_add (almostAdd _ _) (add_le_add ih le_rfl)
      _ = (↑(n + 1) : ℝ) * (|oddPart h a| + C) := by push_cast; ring

-- project-01 · P.M35981 · lines 68–79 · two-step recurrence for exact solutions
private theorem quadraticMultiples (q : T → ℝ) (quadratic : ∀ a b, parallelogramDefect q a b = 0)
    (a : T) (n : ℕ) : q (n • a) = (n : ℝ) ^ 2 * q a := by
  have qZero : q 0 = 0 := by
    have atZero := quadratic 0 0
    simp only [parallelogramDefect, add_zero, sub_zero] at atZero
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [qZero]
  | one => simp
  | more n hn hs =>
    have recurrence := quadratic ((n + 1) • a) a
    have predecessor : (n + 1) • a - a = n • a := by rw [succ_nsmul, add_sub_cancel_right]
    rw [parallelogramDefect, ← succ_nsmul, predecessor, hn, hs] at recurrence
    push_cast at recurrence ⊢
    nlinarith only [recurrence]

-- project-01 · P.M35981 · lines 6–93 · v537254 · adapted
/-- The dyadic quadratic limit is also the limit along all natural multiples. -/
theorem existsQuadraticLimitFromBoundedDefect (h : T → ℝ) (C : ℝ)
    (defectBound : ∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) :
    ∃ q : T → ℝ, (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (𝓝 (q a))) ∧
      (∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) ∧
      ∀ a, |h a + h (-a) - 2 * q a| ≤ C := by
  have Cnonneg : 0 ≤ C := (abs_nonneg _).trans (defectBound 0 0)
  have bounded (a b : T) : |sourceDefect h a b| ≤ C := defectBound a b
  have evenBound (a b : T) : |parallelogramDefect (evenPart h) a b| ≤ C := by
    rw [evenDefectEq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (abs_add_le _ _).trans (by linarith [bounded a b, bounded (-a) (-b)])
  have oddBound (a b : T) : |oddPart h (a + b) - oddPart h a - oddPart h b| ≤ C := by
    rw [oddAddErrorEq, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have first := abs_sub_le (sourceDefect h a b) 0 (sourceDefect h (-a) (-b))
    have second := abs_sub_le (sourceDefect h b a) 0 (sourceDefect h (-b) (-a))
    simp only [sub_zero, zero_sub, abs_neg] at first second
    exact (abs_add_le _ _).trans (by
      linarith [bounded a b, bounded (-a) (-b), bounded b a, bounded (-b) (-a)])
  obtain ⟨q, quadratic, evenClose⟩ := dyadicQuadraticApproximation (evenPart h) C evenBound
  have exactLaw (a b : T) : q (a + b) + q (a - b) = 2 * q a + 2 * q b := by
    have equation := quadratic a b
    unfold parallelogramDefect at equation
    linarith
  refine ⟨q, fun a => ?_, exactLaw, fun a => ?_⟩
  · have linearNumerator (n : ℕ) (nLarge : 1 ≤ n) :
        |h (n • a) - (n : ℝ) ^ 2 * q a| ≤ (n : ℝ) * (|oddPart h a| + 3 * C / 2) := by
      rw [← quadraticMultiples q quadratic a n]
      have split :
          h (n • a) - q (n • a) = (evenPart h (n • a) - q (n • a)) + oddPart h (n • a) := by
        unfold evenPart oddPart
        ring
      have nLarge' : 1 ≤ (n : ℝ) := by exact_mod_cast nLarge
      rw [split]
      calc
        _ ≤ |evenPart h (n • a) - q (n • a)| + |oddPart h (n • a)| := abs_add_le _ _
        _ ≤ C / 2 + n * (|oddPart h a| + C) :=
          add_le_add (evenClose _) (oddMultipleBound h C oddBound a n)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right nLarge' Cnonneg]
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop 1).mono fun n hn => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (|oddPart h a| + 3 * C / 2)))
    have nPos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have normalize :
        h (n • a) / (n : ℝ) ^ 2 - q a =
          (h (n • a) - (n : ℝ) ^ 2 * q a) / (n : ℝ) ^ 2 := by field_simp
    rw [Real.dist_eq, normalize, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    calc
      _ ≤ ((n : ℝ) * (|oddPart h a| + 3 * C / 2)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (linearNumerator n hn) (sq_nonneg _)
      _ = _ := by field_simp
  · have identity : h a + h (-a) - 2 * q a = 2 * (evenPart h a - q a) := by unfold evenPart; ring
    rw [identity, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [evenClose a]

-- project-01 · P.M62711 · line 37 · w626589
/-- Canonical height is the limit chosen from the sequence on all natural multiples. -/
noncomputable def canonicalHeight (h : T → ℝ) (a : T) : ℝ :=
  limUnder atTop fun n : ℕ => h (n • a) / n ^ 2

-- project-01 · P.M35981 · lines 94–100 · w914363 · adapted
/-- For nonnegative heights the canonical choice is nonnegative and inherits the exact law. -/
theorem canonicalHeightFromBoundedDefect :
    ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
      (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) →
      let q := canonicalHeight h
      ((∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (𝓝 (q a))) ∧
        ((∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)) ∧
        ∀ a, |h a + h (-a) - 2 * q a| ≤ 4 * C := by
  intro T _ h C nonnegative defectBound q
  obtain ⟨limitHeight, limit, exactParallelogram, evenClose⟩ :=
    existsQuadraticLimitFromBoundedDefect h C defectBound
  have chosen : q = limitHeight := funext fun a => (limit a).limUnder_eq
  rw [chosen]
  have Cnonneg : 0 ≤ C := (abs_nonneg _).trans (defectBound 0 0)
  refine ⟨⟨limit, ⟨fun a => ?_, exactParallelogram⟩⟩, fun a => (evenClose a).trans (by linarith)⟩
  exact ge_of_tendsto' (limit a) fun n => div_nonneg (nonnegative _) (sq_nonneg _)

end CanonicalHeightFromDefectTeaching
