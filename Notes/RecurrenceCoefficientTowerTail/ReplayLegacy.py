#!/usr/bin/env python3
"""Compare the readable bounds with authenticated Edition slices.

No original proof text is stored in this script. The small selected bodies
are read from the checked-out Edition and sent directly to the pinned Lean.
"""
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
        299,
        301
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
LEGACY_CHECK = r"""namespace RecurrenceCoefficientTowerTailAudit
open ArithmeticCore.E.TowerArith
open ArithmeticCore.Roth2.Subspace2
open ArithmeticCore.Roth2.Subspace2.ExponentialSums
open RecurrenceCoefficientTowerTeaching

theorem specializedZeroParameter (prior : Kappa39Envelope fixedK39) {y n d : ℕ}
    (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 400 (kappa40_2 fixedK39 n d 0) :=
  zeroParameterBelowTower prior hy hn hd

theorem specializedRecurrenceTail (prior : Kappa39Envelope fixedK39) {y n d : ℕ} {e : ℕ}
    (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    ImportedBelow 4 y 420
      (exponentialZeroBoundConstant (kappa40_2 fixedK39) heightGapDenominator n e d) :=
  recurrenceCoefficientBelowTower prior hy hn he hd

theorem specializedExplicitCap (prior : Kappa39Envelope fixedK39) (n e d : ℕ) :
    exponentialZeroBoundConstant (kappa40_2 fixedK39) heightGapDenominator n e d ≤
      explicitRecBound n e d :=
  recurrenceCoefficientLeExplicitTower prior n e d

set_option smartUnfolding false in
example (prior : Kappa39Envelope fixedK39) :
    (type_of% (@representedEarlierK39 prior)) = Kappa39Envelope fixedK39 := rfl
set_option smartUnfolding false in
example : (type_of% @specializedZeroParameter) = (type_of% @default_kappa40_zero_below) := rfl
set_option smartUnfolding false in
example : (type_of% @specializedRecurrenceTail) = (type_of% @default_rec_bound_below) := rfl
set_option smartUnfolding false in
example : (type_of% @specializedExplicitCap) = (type_of% @rec_bound_le_explicit) := rfl

#print axioms default_kappa40_zero_below
#print axioms default_rec_bound_below
#print axioms rec_bound_le_explicit
#print axioms specializedZeroParameter
#print axioms specializedRecurrenceTail
#print axioms specializedExplicitCap

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``default_kappa40_zero_below, ``default_rec_bound_below, ``rec_bound_le_explicit,
      ``specializedZeroParameter, ``specializedRecurrenceTail, ``specializedExplicitCap] do
    let axioms ← collectAxioms decl
    unless axioms.size == allowed.length && axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[``specializedExplicitCap]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == ``default_kappa40_zero_below || name == ``default_rec_bound_below || name == ``rec_bound_le_explicit then
        throwError "Adapted proof called old proof {name}"
      if (env.getModuleIdxFor? name).isNone then
        if let some info := env.find? name then
          for dependency in info.getUsedConstantsAsSet do
            unless seen.contains dependency do pending := pending.push dependency
  let stages := [``zeroParameterBelowTower,
    `RecurrenceCoefficientTowerTeaching.heightGapDenominatorBelow,
    `RecurrenceCoefficientTowerTeaching.prefixMaximumBelow,
    ``recurrenceCoefficientBelowTower, ``recurrenceCoefficientLeExplicitTower]
  for stage in stages do
    unless seen.any (fun n => n == stage || privateToUserName? n == some stage) do
      throwError "Missing the actual new stage {stage}"
  logInfo "Three complete types match the literal default kernel under the same earlier K39 proof input; actual new stages used"

end RecurrenceCoefficientTowerTailAudit
"""

p = {
    "proof": (HERE / "Proof.lean").read_bytes().decode(),
    "stock": (HERE / "Check.lean").read_bytes().decode(),
    "legacyCheck": LEGACY_CHECK,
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
parts.append(body_without_imports(p["proof"]))
parts += ["namespace ArithmeticCore.Roth2.Subspace2.ExponentialSums",
  "open ArithmeticCore.E.TowerArith RecurrenceCoefficientTowerTeaching",
  "section OldSupport",
  "variable {y n N q d t s u : ℕ}",old_support,"end OldSupport",
  """def fixedK39 : ℕ → ℕ → ℕ → ℕ :=
  importedKappa39 defaultKappa30 secondMinkowskiConstant (reducedBasisConstant integralApproximationDegreeFactor)
    (wedgeRigidityConstant secondMinkowskiConstant) integralPointScalingConstant"""]
parts += ["section OriginalTail",
  "variable (prior : Kappa39Envelope fixedK39)",
  "include prior",
  "variable {y n N q d t s u : ℕ}"]
assert old_header.endswith(":= by") and old_header.startswith("theorem default_kappa39_below ")
parts.append("/- Only the archived contract is used; its proof is the explicit prior. -/")
parts.append(old_header.replace("default_kappa39_below","representedEarlierK39",1)+ "\n  exact prior hy hn hd ht")
for i, old in enumerate(old_tail):
    if i==0:
        assert old.count("default_kappa39_below ")==1
        old=old.replace("default_kappa39_below ", "representedEarlierK39 prior ",1)
    elif i==1:
        assert old.count("default_kappa40_zero_below hy")==1
        old=old.replace("default_kappa40_zero_below hy","default_kappa40_zero_below prior hy",1)
    else:
        assert old.count("default_rec_bound_below (")==1
        old=old.replace("default_rec_bound_below (","default_rec_bound_below prior (",1)
    parts.append(old)
parts += ["end OriginalTail", "end ArithmeticCore.Roth2.Subspace2.ExponentialSums",
          p["legacyCheck"],body_without_imports(p["stock"])]
payload=("\n".join(parts)).encode()
print("literal recurrence coefficient legacy / stock comparison",len(payload),"bytes SHA-256",hashlib.sha256(payload).hexdigest(),flush=True)
for component in ("proof","legacyCheck","stock"):
    b=p[component].encode(); print(component,len(b),hashlib.sha256(b).hexdigest(),flush=True)
subprocess.run(
    ["lean", "--stdin", "--error=hasSorry", "-DautoImplicit=false",
     "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"],
    cwd=ROOT, input=payload, timeout=90, check=True,
)
