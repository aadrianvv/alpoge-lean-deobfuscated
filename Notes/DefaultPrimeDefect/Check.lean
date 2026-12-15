module

import all Notes.DefaultPrimeDefect.Proof
meta import Lean

open DefaultPrimeDefectTeaching
open RationalAbcReading (FiniteBound FiniteBoundMonotone UniformFiniteBound)

-- The written contract keeps the preliminary estimate at exactly its stated inputs.
set_option smartUnfolding false in
example {growth : ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : ∀ {a s n k P : ℕ}, 2 ≤ P → s ≤ P → a ≤ 2 ^ 15 * P ^ 3 →
      0 < n → 4 * n ≤ 2 ^ (800 * P) → k ≤ 2 ^ (2 ^ 17 * (P * n)) →
      growth a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)))
    {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hsk : s ≤ k) :
    growth k s n k ≤ 2 ^ ((k + 2) ^ 80) :=
  enlargedGrowthBelowDefault prior hn hnk hsk

example {C : FiniteBound} {growth : ℕ → ℕ → ℕ → ℕ → ℕ}
    (prior : PriorHeightConductorBound growth) (source : UniformFiniteBound C growth)
    (raise : FiniteBoundMonotone C)
    (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hsk : s ≤ k) :
    C ι κ φ n s k (2 ^ ((k + 2) ^ 80)) (2 ^ ((k + 2) ^ 80)) :=
  useDefaultPrimeDefectCutoffs prior source raise ι κ φ n s k hι hκ hφ hn hnk hsk

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let some (.thmInfo transfer) := env.checked.get.find?
      ``DefaultPrimeDefectTeaching.useDefaultPrimeDefectCutoffs
    | throwError "Cannot inspect the cutoff-transfer proof"
  unless transfer.value.getUsedConstantsAsSet.contains
      ``DefaultPrimeDefectTeaching.enlargedGrowthBelowDefault do
    throwError "Cutoff transfer does not use the proved numeric budget"
  for decl in [``DefaultPrimeDefectTeaching.enlargedGrowthBelowDefault,
      ``DefaultPrimeDefectTeaching.useDefaultPrimeDefectCutoffs] do
    let used ← collectAxioms decl
    let extra := used.filter (fun x => !([``propext, ``Classical.choice, ``Quot.sound] : List Name).contains x)
    unless extra.isEmpty do
      throwError "Unexpected axioms for {decl}: {extra}"
  logInfo "Numeric budget, both cutoff contracts and the proof dependency checked."
