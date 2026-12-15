import P.SpecialPoints.M.MatrixWordSpanningWithDenominators

set_option autoImplicit false

/-!
# Short matrix words and an integer common denominator

The word-span filtration can strictly grow only while its dimension grows.
After stabilization, choose a basis of short words, record its integer entries
in the columns of a matrix, and recover the coordinates using its Gram matrix.
-/

namespace ShortMatrixWordsTeaching

open Matrix Submodule Module
open PureShimuraBounds2.W (slack)

variable {σ : Type} {n H : ℕ}

-- project-zilber-pink · P.M47473 · lines 9–19 · adapted
theorem shortWordEntryBound {A : σ → Matrix (Fin n) (Fin n) ℤ}
    (generatorBound : ∀ a i j, |A a i j| ≤ H) (w : List σ) :
    ∀ i j, |(w.map A).prod i j| ≤ (n * H + 1) ^ w.length := by
  induction w with
  | nil =>
    intro i j
    rw [List.map_nil, List.prod_nil, one_apply]
    split_ifs <;> simp
  | cons a tail inductionBound =>
    intro i j
    rw [List.map_cons, List.prod_cons, mul_apply]
    have summandBound (k : Fin n) :
        |A a i k * (tail.map A).prod k j| ≤ H * (n * H + 1) ^ tail.length := by
      rw [abs_mul]
      exact mul_le_mul (generatorBound a i k) (inductionBound k j) (abs_nonneg _) H.cast_nonneg
    calc
      |∑ k, A a i k * (tail.map A).prod k j| ≤ ∑ k, |A a i k * (tail.map A).prod k j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Fintype.card (Fin n)) • (H * (n * H + 1) ^ tail.length : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ (fun k _ => summandBound k)
      _ ≤ (n * H + 1) ^ (a :: tail).length := by
        rw [Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, List.length_cons, pow_succ']
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

-- project-zilber-pink · P.M47473 · lines 20–41 · adapted
theorem shortWordsSpanGeneratedAlgebra
    {K R : Type} [Field K] [Ring R] [Algebra K R] [Module.Finite K R]
    (A : σ → R) {x : R} (generated : x ∈ Algebra.adjoin K (Set.range A)) :
    x ∈ span K (Set.range fun w : {w : List σ // w.length ≤ finrank K R} => (w.1.map A).prod) := by
  let wordSpan (k : ℕ) :=
    span K (Set.range fun w : {w : List σ // w.length ≤ k} => (w.1.map A).prod)
  have emptyWord (k : ℕ) : 1 ∈ wordSpan k :=
    subset_span ⟨⟨[], Nat.zero_le _⟩, rfl⟩
  have lengthStep (k : ℕ) : wordSpan k ≤ wordSpan (k + 1) := by
    apply span_mono
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨w.1, w.2.trans k.le_succ⟩, rfl⟩
  have prependGenerator (k : ℕ) (a : σ) :
      wordSpan k ≤ (wordSpan (k + 1)).comap (LinearMap.mulLeft K (A a)) := by
    apply span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact subset_span ⟨⟨a :: w.1, Nat.succ_le_succ w.2⟩, rfl⟩
  -- Once a plateau occurs, a longer word still reduces to the preceding span.
  have plateauPersists (k : ℕ) (stable : wordSpan (k + 1) ≤ wordSpan k) :
      wordSpan (k + 2) ≤ wordSpan (k + 1) := by
    apply span_le.mpr
    rintro _ ⟨⟨w, lengthBound⟩, rfl⟩
    cases w with
    | nil => exact emptyWord _
    | cons a tail =>
      have tailInNext : (tail.map A).prod ∈ wordSpan (k + 1) :=
        subset_span ⟨⟨tail, Nat.le_of_succ_le_succ lengthBound⟩, rfl⟩
      exact prependGenerator k a (stable tailInNext)
  have strictGrowsDimension (k : ℕ) (notStable : ¬ wordSpan (k + 1) ≤ wordSpan k) :
      finrank K (wordSpan k) < finrank K (wordSpan (k + 1)) :=
    finrank_lt_finrank_of_lt ⟨lengthStep k, notStable⟩
  have plateauOrDimension (k : ℕ) :
      wordSpan (k + 1) ≤ wordSpan k ∨ k < finrank K (wordSpan (k + 1)) := by
    induction k with
    | zero =>
      by_cases stable : wordSpan (0 + 1) ≤ wordSpan 0
      · exact Or.inl stable
      · exact Or.inr ((Nat.zero_le _).trans_lt (strictGrowsDimension 0 stable))
    | succ k inductionStep =>
      rcases inductionStep with stable | belowDimension
      · exact Or.inl (plateauPersists k stable)
      · by_cases stable : wordSpan (k + 2) ≤ wordSpan (k + 1)
        · exact Or.inl stable
        · exact Or.inr ((Nat.succ_le_of_lt belowDimension).trans_lt (strictGrowsDimension (k + 1) stable))
  have stableAtAmbientDimension :
      wordSpan (finrank K R + 1) ≤ wordSpan (finrank K R) :=
    (plateauOrDimension (finrank K R)).resolve_right (finrank_le _).not_gt
  -- The stabilized span contains 1 and is closed under left multiplication by the generators.
  change x ∈ wordSpan (finrank K R)
  suffices actsOnSpan : ∀ y ∈ wordSpan (finrank K R), x * y ∈ wordSpan (finrank K R) by
    simpa only [mul_one] using actsOnSpan 1 (emptyWord _)
  induction generated using Algebra.adjoin_induction with
  | mem _ generator =>
    obtain ⟨a, rfl⟩ := generator
    exact fun y hy => stableAtAmbientDimension (prependGenerator _ a hy)
  | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ smul_mem _ r hy
  | add a b _ _ ha hb => exact fun y hy => (add_mul a b y).symm ▸ add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => exact fun y hy => (mul_assoc a b y).symm ▸ ha _ (hb y hy)

-- project-zilber-pink · P.M47473 · lines 42–86 · adapted
theorem shortBasisWithIntegerCoordinateNumerators (K : Type) [Field K] [CharZero K]
    {A : σ → Matrix (Fin n) (Fin n) ℤ} (generatorBound : ∀ a i j, |A a i j| ≤ H)
    {B : σ → Matrix (Fin n) (Fin n) K} (changeOfScalars : ∀ a, B a = (A a).map (↑)) :
    ∃ (ρ : Type) (_ : Fintype ρ) (w : ρ → List σ) (q : ℤ) (C : Matrix ρ (Fin n × Fin n) ℤ),
      (∀ l, (w l).length ≤ n * n) ∧ q ≠ 0 ∧ q.natAbs ≤ slack n H ∧
        ∀ x ∈ Algebra.adjoin K (Set.range B),
          ∑ l, (∑ p, C l p * x p.1 p.2) • ((w l).map B).prod = (q : K) • x := by
  classical
  have matrixDimension : finrank K (Matrix (Fin n) (Fin n) K) = n * n := by simp [finrank_matrix]
  obtain ⟨ρ, words, -, spansShortWords, independentWords⟩ :=
    exists_linearIndependent' K fun w : {w : List σ // w.length ≤ finrank K (Matrix (Fin n) (Fin n) K)} =>
      (w.1.map B).prod
  let basisIsFinite : Finite ρ := independentWords.finite
  let basisFintype : Fintype ρ := Fintype.ofFinite ρ
  have basisCardLe := independentWords.fintype_card_le_finrank.trans_eq matrixDimension
  -- Flatten each integral word into a column, before changing scalars to K.
  let entries : Matrix (Fin n × Fin n) ρ ℤ :=
    .of fun p l => ((words l).1.map A).prod p.1 p.2
  have entryAfterBaseChange (l i j) :
      ((words l).1.map B).prod i j = entries (i, j) l := by
    have mappedProduct := map_list_prod (Int.castRingHom K).mapMatrix ((words l).1.map A)
    rw [List.map_map] at mappedProduct
    rw [funext changeOfScalars]
    exact (congrFun₂ mappedProduct i j).symm
  let gram := entriesᵀ * entries
  let denominator := gram.det
  let coordinateNumerators := gram.adjugate * entriesᵀ
  have denominatorNonzero : denominator ≠ 0 := by
    intro denominatorZero
    obtain ⟨v, nonzeroV, gramKillsV⟩ := exists_mulVec_eq_zero_iff.mpr denominatorZero
    have entriesKillV : entries *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by
      change (entriesᵀ * entries) *ᵥ v = 0 at gramKillsV
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, gramKillsV, zero_dotProduct])
    -- The norm-square argument was over ℤ. In K, column independence forces v itself to vanish.
    have zeroCombination : ∑ l, (v l : K) • ((words l).1.map B).prod = 0 := by
      ext i j
      simpa [Matrix.sum_apply, entryAfterBaseChange, mulVec, dotProduct, mul_comm] using
        congrArg (Int.cast (R := K)) (congrFun entriesKillV (i, j))
    exact nonzeroV (funext fun l =>
      Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp independentWords _ zeroCombination l))
  have denominatorBound : denominator.natAbs ≤ slack n H := by
    have wordEntryBound (p : Fin n × Fin n) (l : ρ) :
        |entries p l| ≤ (n * H + 1) ^ (n * n) :=
      (shortWordEntryBound generatorBound _ _ _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) ((words l).2.trans_eq matrixDimension))
    have gramDetBound := det_le (abv := .abs) (A := entriesᵀ * entries) fun k l =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        (abs_mul _ _).trans_le (mul_le_mul (wordEntryBound p k) (wordEntryBound p l) (abs_nonneg _) (by positivity)))
    change (entriesᵀ * entries).det.natAbs ≤ slack n H
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, slack]
    refine gramDetBound.trans ?_
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul (Nat.cast_le.2 (Nat.factorial_le basisCardLe))
      ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) basisCardLe)) (by positivity) (by positivity)
  have clearsCoordinates : coordinateNumerators * entries = denominator • (1 : Matrix ρ ρ ℤ) := by
    change (gram.adjugate * entriesᵀ) * entries = gram.det • 1
    rw [Matrix.mul_assoc]
    exact adjugate_mul gram
  have coordinateOnWord (l k : ρ) :
      ∑ p, (coordinateNumerators l p : K) * entries p k =
        if l = k then (denominator : K) else 0 := by
    have entryEquality := congrArg (Int.cast (R := K)) (congrFun₂ clearsCoordinates l k)
    rw [mul_apply, Int.cast_sum] at entryEquality
    simpa [one_apply] using entryEquality
  refine ⟨ρ, inferInstance, fun l => words l, denominator, coordinateNumerators,
    fun l => (words l).2.trans_eq matrixDimension, denominatorNonzero, denominatorBound, ?_⟩
  intro x generated
  have inSpan := spansShortWords ▸ shortWordsSpanGeneratedAlgebra B generated
  clear generated
  induction inSpan using span_induction with
  | mem _ fromBasis =>
    obtain ⟨k, rfl⟩ := fromBasis
    simp [entryAfterBaseChange, coordinateOnWord]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_smul, ha, hb, smul_add]
  | smul a b _ hb =>
    rw [smul_comm, ← hb, Finset.smul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, mul_smul]

end ShortMatrixWordsTeaching
