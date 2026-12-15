import os,sys,hashlib,json,subprocess
from pathlib import Path
artifacts=Path(__file__).resolve().parent
root=artifacts.parents[1]
LEGACY_CHECK = r"""namespace FixedK30TowerAudit
open ArithmeticCore ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.Roth2.Subspace2.ExponentialSums
open FixedK30TowerTeaching FixedProximityTowerTeaching RecurrenceCoefficientTowerTeaching

private theorem fixedPrimeGrowth : PrimeThresholdEnvelope PolyBounds2.exponentialBound :=
  fun {_ _ _} room input => PolyBounds2.imported_below_succ_default room input

set_option smartUnfolding false in
example : normalHeightKernel totalSize compositeKappa PolyBounds2.exponentialBound = defaultKappa30 := rfl

theorem readableFixedK30 (previousSize : RelationSizeEnvelope totalSize)
    (previousAuxiliary : AuxiliaryCostEnvelope compositeKappa) :
    Kappa30Envelope defaultKappa30 :=
  normalHeightKernelBelowTower previousSize previousAuxiliary fixedPrimeGrowth

theorem readableRecurrenceFromTwoBudgets (previousSize : RelationSizeEnvelope totalSize)
    (previousAuxiliary : AuxiliaryCostEnvelope compositeKappa) (n e d : ℕ) :
    exponentialZeroBoundConstant
      (kappa40_2 (proximityCoefficient defaultKappa30)) heightGapDenominator n e d ≤
        explicitRecBound n e d :=
  recurrenceCoefficientLeTowerOfKappa30 (readableFixedK30 previousSize previousAuxiliary) n e d

set_option smartUnfolding false in
example (previousSize : RelationSizeEnvelope totalSize) :
    (type_of% (@representedEarlierK22 previousSize)) = RelationSizeEnvelope totalSize := rfl
set_option smartUnfolding false in
example (previousAuxiliary : AuxiliaryCostEnvelope compositeKappa) :
    (type_of% (@representedEarlierK28 previousAuxiliary)) = AuxiliaryCostEnvelope compositeKappa := rfl
set_option smartUnfolding false in
example : (type_of% @readableFixedK30) = (type_of% @default_kappa30_below) := rfl

set_option smartUnfolding false in
example : (type_of% @readableRecurrenceFromTwoBudgets) =
    (RelationSizeEnvelope totalSize → AuxiliaryCostEnvelope compositeKappa → ∀ n e d : ℕ,
      exponentialZeroBoundConstant
        (kappa40_2 (importedKappa39 defaultKappa30 secondMinkowskiConstant
          (reducedBasisConstant integralApproximationDegreeFactor)
          (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant))
        heightGapDenominator n e d ≤ explicitRecBound n e d) := rfl

#print axioms readableFixedK30
#print axioms default_kappa30_below
#print axioms readableRecurrenceFromTwoBudgets

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``readableFixedK30, ``default_kappa30_below, ``readableRecurrenceFromTwoBudgets] do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := [``default_kappa30_below,
    `ArithmeticCore.Roth2.Subspace2.default_kappa30_valid,
    `ArithmeticCore.Roth2.Subspace2.explicit_rec_bound_valid]
  let required := [`FixedK30TowerTeaching.paddedRelationSizeBelow,
    `FixedK30TowerTeaching.blockSizeAfterPaddingBelow,
    `FixedK30TowerTeaching.primeThresholdAfterBlockBelow, ``block_size_tower_bound,
    ``PolyBounds2.imported_below_succ_default, ``normalHeightKernelBelowTower,
    ``wedgeCoefficientBelowTower, ``proximityCoefficientBelowTower,
    ``zeroParameterBelowTower, ``recurrenceCoefficientLeTowerOfKappa30]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``readableRecurrenceFromTwoBudgets]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if forbidden.contains name then
        throwError "Unexpected use of {name}"
      if (env.getModuleIdxFor? name).isNone then
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            unless seen.contains dep do pending := pending.push dep
  for stage in required do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Missing the actual new stage {stage}"
  logInfo "Exact original K30 at the two earlier budgets; same literal default coefficient and downstream proof"

end FixedK30TowerAudit
"""
p={
    "proof": (artifacts/"Frontier.lean").read_bytes().decode(),
    "priorProof": (artifacts/"Proof.lean").read_bytes().decode(),
    "wedge": (artifacts/"WedgeAndProximity.lean").read_bytes().decode(),
    "assemble": (artifacts/"Assembly.lean").read_bytes().decode(),
    "check": LEGACY_CHECK,
    "sources": [],
}
plan=[
  {
    "key": "Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean",
    "expected": "4e3771e4b8ad66ec5b47df5b683dddc178e6e3ad",
    "kind": "StatementData",
    "span": [
      [
        13,
        15
      ]
    ]
  },
  {
    "key": "Edition/P/Arithmetic/N/NumberFieldCoordinateReductionData.lean",
    "expected": "d334ed87636fbce503290666f28bfb85b57b6acb",
    "kind": "ArithmeticCore",
    "span": [
      [
        18,
        22
      ]
    ]
  },
  {
    "key": "Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean",
    "expected": "f0ce604b298ec3b9198d9017cd9772532506ff94",
    "kind": "ArithmeticCore.E.TowerArith",
    "span": [
      [
        14,
        73
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/B/BivariateExponentGapStatements.lean",
    "expected": "6adf41fe5992654bf510046bde5847f34d9171a3",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        33,
        33
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/E/ExponentialZeroHeightBoundParameters.lean",
    "expected": "c40911b88ae6403b5bd76aa3271b250a14eede41",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        40,
        41
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/E/ExplicitHeightGapForNontorsionElements.lean",
    "expected": "aec41ec9c271bda4419f4833f2690c26ef4057cf",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        18,
        20
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean",
    "expected": "2e860201b8905bc0a0124268349663e47b9f001a",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        47,
        48
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/S/SuccessiveMinimaAndSubspaceReductions.lean",
    "expected": "b23b2215918291f4b810ac4ce29a3d2d8d1ea2ac",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        98,
        100
      ],
      [
        139,
        143
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/S/SubspaceAndUnitEquationBoundAssembly.lean",
    "expected": "863436f61a426185fd360c30b194267c7e9db5ae",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        14,
        15
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/E/ExplicitConstantDefinitions.lean",
    "expected": "3ffba8305e913416ed41ad760d21d73c7c1e4cba",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        13,
        22
      ]
    ]
  },
  {
    "key": "Edition/P/Arithmetic/D/DoubleExponentialPrimeDefectBound.lean",
    "expected": "47d5979eae07f356028df690cc5bb51062c923c5",
    "kind": "ArithmeticCore.PolyBounds2",
    "span": [
      [
        14,
        14
      ],
      [
        42,
        44
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/W/WittCofactorsAndMinorElimination.lean",
    "expected": "0d1df581e7c671fa0a542d5142e88fdc72e03f15",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        53,
        53
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/D/DiscriminantControlledArithmeticBounds.lean",
    "expected": "f4ee3f7bd8c96aa30da8419e6132cc4bd4ac01ce",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        17,
        17
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/M/MultiIndexPresentationConstants.lean",
    "expected": "757ec38fcf13b55ea9976c457630a633eab7f416",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        15,
        26
      ],
      [
        29,
        40
      ],
      [
        44,
        53
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/A/ArithmeticAuxiliaryDataRequirements.lean",
    "expected": "daf3ab03f46dd97e7ffe767dbb2cd506eb7c56b3",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        129,
        130
      ],
      [
        136,
        144
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/I/ImportedKappaComputationStatement.lean",
    "expected": "4ccbae0f031568daebf55c23c15d09368adbc276",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        16,
        16
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/A/ArithmeticAnnihilatorBoundAssembly.lean",
    "expected": "1df7843c55bfbe6b75390e3317137ef30f8ddc01",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        17,
        18
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/U/UniformPrimeSelectionConditions.lean",
    "expected": "206841e25d3f4842b5800aebcc55bf500895bd6f",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        41,
        41
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/N/NormalHeightAndExponentRescaling.lean",
    "expected": "f57b75a67dad6ff2438bf9b84fb9110420b88bf3",
    "kind": "ArithmeticCore.Roth2.Subspace2",
    "span": [
      [
        62,
        63
      ]
    ]
  },
  {
    "key": "Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean",
    "expected": "7ee20e7faa406a633f4bf379c23792335c89797f",
    "kind": "original",
    "span": [
      [
        14,
        14
      ],
      [
        41,
        41
      ],
      [
        213,
        214
      ],
      [
        230,
        231
      ],
      [
        253,
        263
      ]
    ]
  }
]
for source in plan:
    data=(root/source["key"]).read_bytes()
    actual=hashlib.sha1((f"blob {len(data)}"+"\0").encode()+data).hexdigest()
    if actual!=source["expected"]:
        raise RuntimeError(f"{source['key']}: expected {source['expected']}, got {actual}")
    lines=data.decode().split("\n")
    chosen=["\n".join(lines[a-1:b]) for a,b in source["span"]]
    p["sources"].append(dict(source,chosen=chosen))
def body_without_imports(s):
    return "\n".join(l for l in s.split("\n") if not l.startswith("import "))
parts=["""import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
set_option linter.unusedVariables false
"""]
for source in p["sources"]:
    key,sha,namespace,spans=source["key"],source["expected"],source["kind"],source["span"]
    parts.append(f"/- {key} {sha}; selection {spans} -/")
    chosen=source["chosen"]
    if namespace=="original":
        parts += ["namespace ArithmeticCore.Roth2.Subspace2",*chosen[:2],"end ArithmeticCore.Roth2.Subspace2"]
        size_header,aux_header,old_target=chosen[2:]
    else:
        parts.append(f"namespace {namespace}")
        if namespace in {"ArithmeticCore.E.TowerArith","ArithmeticCore.PolyBounds2"}:
            parts.append("open StatementData ArithmeticCore.E")
        parts.extend(chosen)
        parts.append(f"end {namespace}")
parts.extend(body_without_imports(p[name]) for name in ("priorProof","wedge","assemble","proof"))
parts += ["namespace ArithmeticCore.Roth2.Subspace2.ExponentialSums",
    "open ArithmeticCore.E.TowerArith FixedK30TowerTeaching",
    "section EarlierSize", "variable (previousSize : RelationSizeEnvelope totalSize)",
    "include previousSize","variable {y n N q d t s u : ℕ}"]
assert size_header.startswith("theorem kappa22_below ") and size_header.endswith(":= by")
parts.append(size_header.replace("kappa22_below","representedEarlierK22",1)+ "\n  exact previousSize hy hN hq hd ht hu")
parts += ["end EarlierSize", "section EarlierAuxiliary",
    "variable (previousAuxiliary : AuxiliaryCostEnvelope compositeKappa)",
    "include previousAuxiliary","variable {y n N q d t s u : ℕ}"]
assert aux_header.startswith("theorem kappa28_below ") and aux_header.endswith(":= by")
parts.append(aux_header.replace("kappa28_below","representedEarlierK28",1)+ "\n  exact previousAuxiliary hy hN hq hd ht hu")
parts += ["end EarlierAuxiliary", "section OriginalTail",
    "variable (previousSize : RelationSizeEnvelope totalSize)",
    "variable (previousAuxiliary : AuxiliaryCostEnvelope compositeKappa)",
    "include previousSize previousAuxiliary", "variable {y n N q d t s u : ℕ}"]
assert old_target.count("kappa22_below hy")==1 and old_target.count("kappa28_below hy")==1
parts.append(old_target.replace("kappa22_below hy","representedEarlierK22 previousSize hy",1)
    .replace("kappa28_below hy","representedEarlierK28 previousAuxiliary hy",1))
parts += ["end OriginalTail", "end ArithmeticCore.Roth2.Subspace2.ExponentialSums",p["check"]]
payload=("\n".join(parts)).encode()
print("literal K30 frontier with both earlier numeric budgets",len(payload),"bytes SHA-256",hashlib.sha256(payload).hexdigest(),flush=True)
for component in ("proof","priorProof","wedge","assemble","check"):
    b=p[component].encode(); print(component,len(b),hashlib.sha256(b).hexdigest(),flush=True)
subprocess.run(["lean","--stdin","--error=hasSorry","-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3"],
    input=payload,cwd=root,timeout=90,check=True)
