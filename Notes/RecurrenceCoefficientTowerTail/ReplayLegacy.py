#!/usr/bin/env python3
"""Replay exact numeric types at the literal archived default K30 coefficient.

The selected older bodies come from authenticated Edition files, not from
this script. Only the earlier numeric 340-envelope is passed explicitly.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PLAN = [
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
    "key": "Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean",
    "expected": "f0ce604b298ec3b9198d9017cd9772532506ff94",
    "kind": "ArithmeticCore.E.TowerArith",
    "span": [
      [
        14,
        63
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
    "key": "Edition/P/Arithmetic/D/DoubleExponentialPrimeDefectBound.lean",
    "expected": "47d5979eae07f356028df690cc5bb51062c923c5",
    "kind": "ArithmeticCore.PolyBounds2",
    "span": [
      [
        14,
        14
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
        48,
        64
      ],
      [
        253,
        254
      ],
      [
        265,
        297
      ],
      [
        299,
        325
      ],
      [
        327,
        336
      ],
      [
        338,
        357
      ],
      [
        359,
        365
      ]
    ]
  }
]
LEGACY_CHECK = r"""namespace FixedProximityTowerAudit
open ArithmeticCore.E.TowerArith ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.Roth2.Subspace2.ExponentialSums
open FixedProximityTowerTeaching RecurrenceCoefficientTowerTeaching

private def actualK39 : ℕ → ℕ → ℕ → ℕ :=
  importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant

theorem readableWedge (previous : Kappa30Envelope defaultKappa30)
    {y n d s u : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y)
    (hs : ImportedBelow 0 y 10 s) (hu : ImportedBelow 0 y 20 u) :
    ImportedBelow 4 y 370 (wedgeHeightBoundConstant defaultKappa30 secondMinkowskiConstant
      (reducedBasisConstant integralApproximationDegreeFactor) n (n + 1) d s u) :=
  wedgeCoefficientBelowTower previous hy hn hd hs hu

theorem readableProximity (previous : Kappa30Envelope defaultKappa30)
    {y n d t : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y)
    (ht : ImportedBelow 0 y 0 t) :
    ImportedBelow 4 y 380 (actualK39 n d t) :=
  proximityCoefficientBelowTower previous hy hn hd ht

theorem readableK40Zero (previous : Kappa30Envelope defaultKappa30)
    {y n d : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 400 (kappa40_2 actualK39 n d 0) :=
  zeroParameterBelowTower (proximityEnvelopeOfKappa30 previous) hy hn hd

theorem readableK40Tail (previous : Kappa30Envelope defaultKappa30)
    {y n d : ℕ} {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 420
      (exponentialZeroBoundConstant (kappa40_2 actualK39) heightGapDenominator n e d) :=
  recurrenceCoefficientBelowTower (proximityEnvelopeOfKappa30 previous) hy hn he hd

theorem readableRecurrence (previous : Kappa30Envelope defaultKappa30) (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 actualK39) heightGapDenominator n e d ≤
      explicitRecBound n e d :=
  recurrenceCoefficientLeTowerOfKappa30 previous n e d

set_option smartUnfolding false in
example : defaultKappa30 =
    kappa30_2 (importedKappa29
      (blockPrimeSelectionBound ArithmeticCore.PolyBounds2.exponentialBound ArithmeticCore.importedBlockSize)
      compositeKappa) := rfl
set_option smartUnfolding false in
example : proximityCoefficient defaultKappa30 = actualK39 := rfl

set_option smartUnfolding false in
example (previous : Kappa30Envelope defaultKappa30) :
    (type_of% (@representedEarlierK30 previous)) = Kappa30Envelope defaultKappa30 := rfl
set_option smartUnfolding false in
example : (type_of% @readableWedge) = (type_of% @kappa37_succ_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableProximity) = (type_of% @default_kappa39_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK40Zero) = (type_of% @default_kappa40_zero_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableK40Tail) = (type_of% @default_rec_bound_below) := rfl
set_option smartUnfolding false in
example : (type_of% @readableRecurrence) = (type_of% @rec_bound_le_explicit) := rfl

#print axioms readableWedge
#print axioms readableProximity
#print axioms readableRecurrence
#print axioms kappa37_succ_below
#print axioms default_kappa39_below
#print axioms rec_bound_le_explicit

open Lean in
set_option maxHeartbeats 6000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``readableWedge, ``readableProximity, ``readableRecurrence,
      ``readableK40Zero, ``readableK40Tail,
      ``kappa37_succ_below, ``default_kappa39_below, ``default_kappa40_zero_below,
      ``default_rec_bound_below, ``rec_bound_le_explicit] do
    let used ← collectAxioms decl
    unless used.size == allowed.length && used.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {used}"
  let forbidden := [``kappa37_succ_below, ``default_kappa39_below,
    ``default_kappa40_zero_below, ``default_rec_bound_below, ``rec_bound_le_explicit]
  let required := [`FixedProximityTowerTeaching.wedgeSummandBelow,
    `FixedProximityTowerTeaching.wedgeSumBelow, ``wedgeCoefficientBelowTower,
    ``proximityCoefficientBelowTower, ``proximityEnvelopeOfKappa30,
    ``recurrenceCoefficientLeTowerOfKappa30, ``zeroParameterBelowTower,
    ``recurrenceCoefficientBelowTower, ``recurrenceCoefficientLeExplicitTower]
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``readableRecurrence]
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
  logInfo "Literal default K30; same exact earlier numeric proof input; new wedge, K39 and recurrence stages compose"

end FixedProximityTowerAudit
"""

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--legacy-only", action="store_true",
                    help="run only the authenticated original comparison and its proof-use gate")
args = parser.parse_args()
p = {
    "proof": (HERE / "WedgeAndProximity.lean").read_bytes().decode(),
    "priorProof": (HERE / "Proof.lean").read_bytes().decode(),
    "assemble": (HERE / "Assembly.lean").read_bytes().decode(),
    "stock": "" if args.legacy_only else (HERE / "Check.lean").read_bytes().decode(),
    "check": LEGACY_CHECK,
    "sources": [],
}
for source in PLAN:
    data = (ROOT / source["key"]).read_bytes()
    actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if actual != source["expected"]:
        raise RuntimeError(f"{source['key']}: expected {source['expected']}, got {actual}")
    lines = data.decode().split("\n")
    chosen = ["\n".join(lines[first-1:last]) for first, last in source["span"]]
    p["sources"].append(dict(source, chosen=chosen))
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
        old_support,old_header,old_tail=chosen[2],chosen[3],chosen[4:]
    else:
        parts.append(f"namespace {namespace}")
        if namespace=="ArithmeticCore.E.TowerArith":
            parts.append("open StatementData")
        parts.extend(chosen)
        parts.append(f"end {namespace}")
parts += [body_without_imports(p["proof"]),body_without_imports(p["priorProof"]),
          body_without_imports(p["assemble"])]
parts += ["namespace ArithmeticCore.Roth2.Subspace2.ExponentialSums",
  "open ArithmeticCore.E.TowerArith FixedProximityTowerTeaching",
  "section OldSupport",
  "variable {y n N q d t s u : ℕ}",old_support,"end OldSupport",
  "section OriginalTail",
  "variable (prior : Kappa30Envelope defaultKappa30)",
  "include prior",
  "variable {y n N q d t s u : ℕ}"]
assert old_header.endswith(":= by") and old_header.startswith("theorem default_kappa30_below ")
parts.append("/- Only the archived contract is used; its proof is the explicit prior. -/")
parts.append(old_header.replace("default_kappa30_below","representedEarlierK30",1)+ "\n  exact prior hy hN hq hd ht hu")
replacements=[
 ("default_kappa30_below (y :=", "representedEarlierK30 prior (y :="),
 ("kappa37_succ_below hy", "kappa37_succ_below prior hy"),
 ("default_kappa39_below (y :=", "default_kappa39_below prior (y :="),
 ("default_kappa40_zero_below hy", "default_kappa40_zero_below prior hy"),
 ("default_rec_bound_below (", "default_rec_bound_below prior ("),
]
for old,(before,after) in zip(old_tail,replacements,strict=True):
    assert old.count(before)==1, before
    parts.append(old.replace(before,after,1))
parts += ["end OriginalTail", "end ArithmeticCore.Roth2.Subspace2.ExponentialSums",p["check"],body_without_imports(p["stock"])]
payload=("\n".join(parts)).encode()
print("literal K37/K39 and recurrence tail",len(payload),"bytes SHA-256",hashlib.sha256(payload).hexdigest(),flush=True)
for component in ("proof","priorProof","assemble","stock","check"):
    b=p[component].encode(); print(component,len(b),hashlib.sha256(b).hexdigest(),flush=True)
subprocess.run(
    ["lean", "--stdin", "--error=hasSorry", "-DautoImplicit=false",
     "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"],
    cwd=ROOT, input=payload, timeout=90, check=True,
)
