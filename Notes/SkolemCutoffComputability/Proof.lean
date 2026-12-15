import P.Roth.S.SkolemProblemSpecifications

/-!
# Computing the period and the two Skolem cutoffs

This is the numerical part of the zero test. A bounded sum is a natural
recursion that visits one more index at each step. The two coefficient
budgets use the same rectangular sum, with different entries. The
periodicity cutoff then sums one contribution for each possible order,
and adding a period gives the inclusive first-zero cutoff.

Only computability of the supplied functions A and C is assumed here.
Their arithmetic validity and the proof of eventual periodicity are
separate. Source: project-03 P.M99389, lines 11–143.
-/

namespace SkolemCutoffComputabilityTeaching

open ArithmeticCore.Roth2.Subspace2

variable {α : Type*} [Primcodable α]

private theorem computeAdd {f g : α → ℕ} (fComputable : Computable f) (gComputable : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp fComputable gComputable

private theorem computeMul {f g : α → ℕ} (fComputable : Computable f) (gComputable : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp fComputable gComputable

private theorem computePow {f g : α → ℕ} (baseComputable : Computable f) (powerComputable : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp baseComputable powerComputable

private theorem factorialComputable : Computable Nat.factorial := by
  have step : Primrec₂ (fun index previous : ℕ => (index + 1) * previous) :=
    Primrec.nat_mul.comp (Primrec.succ.comp .fst) .snd
  refine (Primrec.nat_rec₁ 1 step).to_comp.of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      change (n + 1) * (Nat.rec 1 (fun i acc => (i + 1) * acc) n) = (n + 1).factorial
      rw [ih, Nat.factorial_succ]

private theorem computeFactorial {f : α → ℕ} (fComputable : Computable f) :
    Computable fun a => (f a).factorial :=
  factorialComputable.comp fComputable

/-- Add the value at the next index to the current running total. -/
theorem computableSumOverRange {count : α → ℕ} {entry : α → ℕ → ℕ}
    (countComputable : Computable count)
    (entryComputable : Computable fun pair : α × ℕ => entry pair.1 pair.2) :
    Computable fun a => ∑ i ∈ Finset.range (count a), entry a i := by
  have step : Computable₂ (fun a (p : ℕ × ℕ) => p.2 + entry a p.1) :=
    computeAdd (Computable.snd.comp .snd)
      (entryComputable.comp (Computable.pair .fst (Computable.fst.comp .snd)))
  refine (Computable.nat_rec countComputable (.const 0) step).of_eq ?_
  intro a
  generalize count a = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

/-- One nested range fold, used for both arithmetic envelopes. -/
private theorem computableRectangleSum {rows columns : α → ℕ} {entry : α → ℕ → ℕ → ℕ}
    (rowsComputable : Computable rows) (columnsComputable : Computable columns)
    (entryComputable : Computable fun triple : α × ℕ × ℕ => entry triple.1 triple.2.1 triple.2.2) :
    Computable fun a => ∑ i ∈ Finset.range (rows a),
      ∑ j ∈ Finset.range (columns a), entry a i j := by
  have entriesForInnerLoop : Computable fun p : (α × ℕ) × ℕ => entry p.1.1 p.1.2 p.2 :=
    entryComputable.comp
      (Computable.pair (Computable.fst.comp .fst) (Computable.pair (Computable.snd.comp .fst) .snd))
  have inner : Computable fun p : α × ℕ => ∑ j ∈ Finset.range (columns p.1), entry p.1 p.2 j :=
    computableSumOverRange (columnsComputable.comp .fst) entriesForInnerLoop
  exact computableSumOverRange rowsComputable inner

private theorem computeResiduePeriod {order : α → ℕ} (orderComputable : Computable order) :
    Computable fun a => skolemResiduePeriod (order a) := by
  have splittingDegreeBound := computeFactorial orderComputable
  have torsionBound := computePow (computeMul (.const 2) splittingDegreeBound)
    (computeAdd splittingDegreeBound (.const 1))
  exact (computeFactorial torsionBound).of_eq fun _ => rfl

private theorem computeCoefficientRadius {order size : α → ℕ}
    (orderComputable : Computable order) (sizeComputable : Computable size) :
    Computable fun a => zeroThreshold (order a) (size a) := by
  have orderFactorial := computeFactorial orderComputable
  have sizePlusOne := computeAdd sizeComputable (.const 1)
  have period := computeResiduePeriod orderComputable
  have interpolationBudget := computeMul orderFactorial (computePow
    (computeMul (computePow orderComputable orderComputable) (computePow sizePlusOne orderComputable))
    orderComputable)
  have radius := computeMul (computeMul (computeMul
    (computePow orderComputable (.const 2)) (computePow sizePlusOne period))
    (computePow (computeMul (.const 2) period) orderComputable)) interpolationBudget
  exact radius.of_eq fun _ => rfl

private theorem computeExponentEnvelope {A : ℕ → ℕ → ℕ → ℕ}
    (AComputable : Computable fun p : ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2)
    {order : α → ℕ} (orderComputable : Computable order) :
    Computable fun a => sumConstA A (order a) := by
  have fetchEntry : Computable fun p : α × ℕ × ℕ => A p.2.1 (order p.1) p.2.2 :=
    AComputable.comp (Computable.pair (Computable.fst.comp .snd)
      (Computable.pair (orderComputable.comp .fst) (Computable.snd.comp .snd)))
  exact (computableRectangleSum (computeAdd orderComputable (.const 1))
    (computeAdd (computeFactorial orderComputable) (.const 1)) fetchEntry).of_eq fun _ => rfl

private theorem computeDiscriminantEnvelope {C : ℕ → ℕ → ℕ}
    (CComputable : Computable fun p : ℕ × ℕ => C p.1 p.2)
    {order : α → ℕ} (orderComputable : Computable order) :
    Computable fun a => sumConstC C (order a) := by
  have fetchEntry : Computable fun p : α × ℕ × ℕ => C p.2.1 p.2.2 := CComputable.comp .snd
  exact (computableRectangleSum (computeAdd orderComputable (.const 1))
    (computeAdd (computeFactorial orderComputable) (.const 1)) fetchEntry).of_eq fun _ => rfl

private theorem computeClassIndexCutoff {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (AComputable : Computable fun p : ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2)
    (CComputable : Computable fun p : ℕ × ℕ => C p.1 p.2)
    {order size : α → ℕ} (orderComputable : Computable order) (sizeComputable : Computable size) :
    Computable fun a => levelBound A C (order a) (size a) := by
  have radius := computeCoefficientRadius orderComputable sizeComputable
  have periodHeight := computeMul (computeResiduePeriod orderComputable) (computeAdd sizeComputable (.const 1))
  have polynomialHeight := computeMul orderComputable radius
  have discrHeight := computeMul (computeDiscriminantEnvelope CComputable orderComputable)
    (computeAdd sizeComputable (.const 2))
  have budget := computeAdd (computeAdd (computeAdd (.const 1) periodHeight) polynomialHeight) discrHeight
  have threshold := computeAdd (computeAdd
    (computeMul (computeExponentEnvelope AComputable orderComputable) budget) radius) (.const 1)
  exact threshold.of_eq fun _ => rfl

private theorem computePeriodicityCutoff {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (AComputable : Computable fun p : ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2)
    (CComputable : Computable fun p : ℕ × ℕ => C p.1 p.2)
    {order size : α → ℕ} (orderComputable : Computable order) (sizeComputable : Computable size) :
    Computable fun a => zeroPeriodicityCutoff A C (order a) (size a) := by
  -- In this summation, the candidate order is the loop index, not the input order.
  have oneOrderContribution : Computable fun p : α × ℕ =>
      skolemResiduePeriod p.2 * (levelBound A C p.2 (size p.1) + 1) :=
    computeMul (computeResiduePeriod .snd)
      (computeAdd (computeClassIndexCutoff AComputable CComputable .snd (sizeComputable.comp .fst)) (.const 1))
  exact (computeAdd (computableSumOverRange (computeAdd orderComputable (.const 1)) oneOrderContribution)
    orderComputable).of_eq fun _ => rfl

private theorem computeFirstZeroCutoff {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (AComputable : Computable fun p : ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2)
    (CComputable : Computable fun p : ℕ × ℕ => C p.1 p.2)
    {order size : α → ℕ} (orderComputable : Computable order) (sizeComputable : Computable size) :
    Computable fun a => zeroSearchCutoff A C (order a) (size a) :=
  (computeAdd (computePeriodicityCutoff AComputable CComputable orderComputable sizeComputable)
    (computeResiduePeriod orderComputable)).of_eq fun _ => rfl

/-- The published period, periodicity cutoff and inclusive first-zero cutoff are computable. -/
theorem computableSkolemPeriodAndCutoffs : SkolemBoundsComputableSpec := by
  intro A C AComputable CComputable
  exact ⟨computeResiduePeriod Computable.id,
    computePeriodicityCutoff AComputable CComputable .fst .snd,
    computeFirstZeroCutoff AComputable CComputable .fst .snd⟩

end SkolemCutoffComputabilityTeaching
