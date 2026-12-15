module

-- The retained inputs are compiled before the two original proof modules.
import P.Consequences.F.FieldDiscriminantFromGeneratorHouse
import P.Consequences.M.MahlerMeasureFromRootHeights
import P.Consequences.N.NumberFieldHeightNonnegativity
import P.Vojta.G.GrowthIterationAndJumpClosure
import all P.Consequences.D.DiscriminantBoundFromMahlerMeasure
import all P.Consequences.M.MahlerMeasureFromHeightBalance
import all Notes.MahlerDiscriminant.Proof
import all Notes.MahlerDiscriminant.IntegerLogBound
import all Notes.MahlerHeightBalance.Proof
import all Notes.MahlerHeightBalance.Endpoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
meta import Lean

/-!
Comparison fixture for project 05 P.M92478. The archive helper and final
branch are literal between the source markers; the binders/prelude around
the final branch reconstruct its local context. See HeightBalance.md.
-/

namespace MahlerHeightBalanceReplay

open NumberField Module Polynomial IntermediateField
open StatementData (ht)

local notation "w047952" => ArithmeticResults.height_nonneg23
local notation "w603515" => ArithmeticResults.PolynomialGrowth3.log_discr_le_mahler_bound

-- BEGIN P.M92478:33–49
private theorem w513871 {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (w998525 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (w137697 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) w463900
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left w998525 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact w998525.trans (mul_le_mul_of_nonneg_left hA hK)
-- END P.M92478:33–49

private theorem originalFinalHeightBalance
    (r : ℕ) (f : ℤ[X]) (c : ℤ) (β : ℂ) [NumberField ℚ⟮β⟯] (G G' : ℕ → ℕ)
    (hFNeZero : f ≠ 0) (w795580 : f.natDegree ≤ r)
    (hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree) (hc : c ≠ 0) (hdisc : f.discr ≠ 0)
    (w652731 : c ∣ (r.factorial : ℤ)) :
    let J := 6 * (r * ((r + 1) * r ^ 2)) + 6
    let N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r))
    let p := f.map (Int.castRingHom ℂ)
    let x := AdjoinSimple.gen ℚ β
    Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| ≤
        finrank ℚ ℚ⟮β⟯ * ((finrank ℚ ℚ⟮β⟯ : ℝ) - 1) * Real.log (2 * p.mahlerMeasure) →
    ((J : ℝ) / 2 - 2) * (ht x) ≤
        Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| +
          Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ + G (J + r) →
    Real.log p.mahlerMeasure ≤
        ((r : ℝ) + 1) * (r : ℝ) ^ 2 * (ht x) →
    (3 : ℕ) ^ N ≤ G' r →
    p.mahlerMeasure ≤ G' r := by
  intro J N p x hF hH w998525 w729139
  have hp : p = f.map (Int.castRingHom ℂ) := rfl
  have w513829 : J = 6 * (r * ((r + 1) * r ^ 2)) + 6 := rfl
  have hN : N = (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) := rfl
  have w110546 : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 hFNeZero
  have w646646 : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have w849331 : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have w251248 : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hFNeZero)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    w251248.trans (w849331 ▸ leadingCoeff_le_mahlerMeasure p)
-- BEGIN P.M92478:165–202
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 w652731)
  have w727569 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have w846386 : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have w856320 : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (w849331 ▸ leadingCoeff_le_mahlerMeasure p)
  have w331450 := w603515 f (w110546.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast w110546
  rw [Real.log_mul two_ne_zero w646646.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at w331450
  rw [w727569] at hH
  have w944725 := w513871 (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast w110546) (by exact_mod_cast hdn) (by exact_mod_cast w795580)
    (w047952 _ x) (Real.log_nonneg hM1) w998525
    (le_of_eq (by rw [w513829]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w854536 : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine w944725.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log w646646).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 w854536
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast w729139
-- END P.M92478:165–202


open Lean
meta section

private def binderModes : Expr → List BinderInfo
  | .forallE _ _ body mode => mode :: binderModes body
  | .letE _ _ _ body _ => binderModes body
  | _ => []

private def requireProofUses (env : Environment) (proof : Name) (required : List Name) :
    Except String Unit := do
  let some (.thmInfo info) := env.checked.get.find? proof
    | throw s!"Missing actual proof body: {proof}"
  let uses := info.value.getUsedConstantsAsSet
  for dependency in required do
    unless uses.contains dependency do
      throw s!"{proof} does not use the required proof {dependency}"

/-- Earlier imported modules cannot depend on the originals or on the local archive fixture. -/
private partial def originalPath (env : Environment) (oldLog oldBalance : ModuleIdx)
    (fixture : NameSet) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    let owner := env.getModuleIdxFor? declaration
    let path := declaration :: parents
    if fixture.contains declaration ||
        owner.any (fun idx => idx.toNat == oldLog.toNat || idx.toNat == oldBalance.toNat) then
      return some path.reverse
    if seen.contains declaration || owner.any (fun idx => decide (idx.toNat < oldLog.toNat)) then
      return ← originalPath env oldLog oldBalance fixture rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    if let .axiomInfo _ := info then
      throw s!"Cannot inspect dependency at or after the original modules: {declaration}"
    let next := info.getUsedConstantsAsSet.toArray.toList.map (fun dependency => (dependency, path))
    originalPath env oldLog oldBalance fixture (next ++ rest) (seen.insert declaration)

run_cmd do
  let env := (← getEnv).setExporting false
  let oldLogModule := `P.Consequences.D.DiscriminantBoundFromMahlerMeasure
  let oldBalanceModule := `P.Consequences.M.MahlerMeasureFromHeightBalance
  let baseCoreModule := `Notes.MahlerDiscriminant.Proof
  let baseLogModule := `Notes.MahlerDiscriminant.IntegerLogBound
  let teachingProofModule := `Notes.MahlerHeightBalance.Proof
  let teachingEndpointModule := `Notes.MahlerHeightBalance.Endpoint
  let some oldLogIndex := env.getModuleIdx? oldLogModule
    | throwError "Missing the original logarithmic module"
  let some oldBalanceIndex := env.getModuleIdx? oldBalanceModule
    | throwError "Missing the original height-balance module"
  let some baseCoreIndex := env.getModuleIdx? baseCoreModule
    | throwError "Missing the readable complex-discriminant module"
  let some baseLogIndex := env.getModuleIdx? baseLogModule
    | throwError "Missing the readable logarithmic module"
  let some teachingProofIndex := env.getModuleIdx? teachingProofModule
    | throwError "Missing the teaching height-balance proof module"
  let some teachingEndpointIndex := env.getModuleIdx? teachingEndpointModule
    | throwError "Missing the teaching exact endpoint module"
  unless oldLogIndex.toNat < oldBalanceIndex.toNat && oldBalanceIndex.toNat < baseCoreIndex.toNat &&
      baseCoreIndex.toNat < baseLogIndex.toNat && baseLogIndex.toNat < teachingProofIndex.toNat &&
      teachingProofIndex.toNat < teachingEndpointIndex.toNat do
    throwError "Import the originals first, then the readable Mahler base, then the teaching endpoint"
  let retained := [`P.Consequences.F.FieldDiscriminantFromGeneratorHouse,
    `P.Consequences.M.MahlerMeasureFromRootHeights, `P.Consequences.N.NumberFieldHeightNonnegativity,
    `P.Vojta.G.GrowthIterationAndJumpClosure]
  for moduleName in retained do
    unless (env.getModuleIdx? moduleName).any (fun idx => decide (idx.toNat < oldLogIndex.toNat)) do
      throwError "A retained input must not use either replaced proof module: {moduleName}"

  let oldScalar :=
    mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.absorb_height_balance_terms
  let oldEndpoint := ``ArithmeticResults.HomogeneousMap.derive_mahler_bound_of_balance
  let oldLog := ``ArithmeticResults.PolynomialGrowth3.log_discr_le_mahler_bound
  let oldLogAlias := ``ArithmeticResults.PolynomialGrowth3.LogDiscrMahlerBound
  let archiveScalar := ``w513871
  let archiveCut := ``originalFinalHeightBalance
  let baseComplex := ``MahlerDiscriminantTeaching.normDiscriminantLeMahlerPower
  let baseLog := ``MahlerDiscriminantTeaching.integerLogDiscriminantLeMahler
  let baseTransport :=
    mkPrivateNameCore baseLogModule `MahlerDiscriminantTeaching.discriminantIntCastToComplex
  let teachingScalar := ``MahlerHeightBalanceTeaching.absorbMahlerHeightFeedback
  let teachingCut := ``MahlerHeightBalanceTeaching.finishMahlerHeightBalance
  let teachingEndpoint := ``MahlerHeightBalanceTeaching.deriveMahlerBoundFromRootHeights
  let teachingBudget :=
    mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.mahlerBudgetFitsGrowthLift
  let teachingScale :=
    mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.nonzeroIntegerScaleGenerates
  let endpointAlias := ``ArithmeticResults.HomogeneousMap.MahlerBoundFromRootHeights
  let owners := [(oldLog, oldLogIndex), (oldEndpoint, oldBalanceIndex),
    (baseComplex, baseCoreIndex), (baseLog, baseLogIndex), (baseTransport, baseLogIndex),
    (teachingScalar, teachingProofIndex), (teachingCut, teachingProofIndex),
    (teachingEndpoint, teachingEndpointIndex), (teachingBudget, teachingEndpointIndex),
    (teachingScale, teachingEndpointIndex)]
  for (declaration, index) in owners do
    unless (env.getModuleIdxFor? declaration).any (fun idx => idx.toNat == index.toNat) do
      throwError "Wrong source module for {declaration}"

  -- Compare the five actual top-level replacements, and the separately extracted original cut.
  let originalPairs := [
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.complex_height_nonneg,
      mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.complexRootHeightNonneg),
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.leading_norm_mul_root_le_mahler,
      mkPrivateNameCore teachingEndpointModule `MahlerHeightBalanceTeaching.leadingNormMulRootLeMahler),
    (oldScalar, teachingScalar),
    (mkPrivateNameCore oldBalanceModule `ArithmeticResults.HomogeneousMap.mahler_parameters_le_lift,
      teachingBudget),
    (oldEndpoint, teachingEndpoint)]
  for (original, adapted) in originalPairs do
    unless (env.getModuleIdxFor? original).any (fun idx => idx.toNat == oldBalanceIndex.toNat) do
      throwError "Wrong original source module for {original}"
    let wanted := if adapted == teachingScalar then teachingProofIndex else teachingEndpointIndex
    unless (env.getModuleIdxFor? adapted).any (fun idx => idx.toNat == wanted.toNat) do
      throwError "Wrong teaching source module for {adapted}"

  let pairs := originalPairs ++ [(archiveScalar, teachingScalar), (archiveCut, teachingCut)]
  for (original, adapted) in pairs do
    let some (.thmInfo a) := env.checked.get.find? original
      | throwError "Missing original proof: {original}"
    let some (.thmInfo b) := env.checked.get.find? adapted
      | throwError "Missing teaching proof: {adapted}"
    let same ← if original == archiveCut then
      Lean.Elab.Command.liftTermElabM do Lean.Meta.isDefEq a.type b.type
    else
      pure (a.type.eqv b.type)
    unless same && a.levelParams == b.levelParams && binderModes a.type == binderModes b.type do
      throwError "The original and teaching types differ for {adapted}"
    if adapted == teachingEndpoint then
      unless b.type.isConstOf endpointAlias do throwError "The original endpoint alias was replaced"
    logInfo m!"Exact type: {original} ↔ {adapted}"

  -- Keep the real P.M74247 theorem, not a local replacement, a matching type alone, or a label.
  let some (.defnInfo logStatement) := env.checked.get.find? oldLogAlias
    | throwError "Missing the original logarithmic statement definition"
  let some (.thmInfo oldLogInfo) := env.checked.get.find? oldLog
    | throwError "Missing the original logarithmic proof"
  let some (.thmInfo baseLogInfo) := env.checked.get.find? baseLog
    | throwError "Missing the readable logarithmic proof"
  unless oldLogInfo.type.isConstOf oldLogAlias do throwError "The original logarithmic alias was replaced"
  let fullLogType ← Lean.Elab.Command.liftTermElabM do
    Lean.Meta.isDefEq logStatement.value baseLogInfo.type
  unless fullLogType && oldLogInfo.levelParams == baseLogInfo.levelParams &&
      binderModes logStatement.value == binderModes baseLogInfo.type do
    throwError "The readable base no longer proves the original logarithmic theorem"

  let needs := [(archiveCut, [archiveScalar, oldLog]),
    (baseLog, [baseComplex, baseTransport]),
    (teachingCut, [teachingScalar, baseLog]),
    (teachingEndpoint, [teachingCut, teachingBudget, teachingScale,
      ``ArithmeticResults.log_discr_le_of_generator_house,
      ``ArithmeticResults.PolynomialGrowth3.log_mahler_le_root_height_bound])]
  for (name, dependencies) in needs do
    if let .error message := requireProofUses env name dependencies then
      throwError "{message}"

  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let audited := (pairs.flatMap fun (old, readable) => [old, readable]) ++ [oldLog, baseLog]
  for declaration in audited.eraseDups do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {declaration}: {unexpected}"

  let fixture := ({} : NameSet).insert archiveScalar |>.insert archiveCut
  let roots := (pairs.map fun (_, adapted) => (adapted, [])) ++ [(baseLog, [])]
  match originalPath env oldLogIndex oldBalanceIndex fixture roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "The teaching proof uses an original proof module or fixture: {path}"
  | .ok none => logInfo "Exact conditional endpoint and local cut; readable P.M74247 proof chain audited."

end
end MahlerHeightBalanceReplay
