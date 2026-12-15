import os,sys,hashlib,json,subprocess
from pathlib import Path
root=Path(os.environ["SIZE_150_EDITION_ROOT"])
artifacts=Path(os.environ["SIZE_150_ARTIFACTS"])
names={
    "proof":"RelationSize.lean",
    "auxiliary":"AuxiliaryCost.lean",
    "frontier":"Frontier.lean",
    "priorProof":"Proof.lean",
    "wedge":"WedgeAndProximity.lean",
    "assemble":"Assembly.lean",
    "check":"ReplayTail.lean",
}
exact_artifact_hashes={
  "proof": "b7ece0c8c789f8f6bb99ec67b1fb1d5246bf6331bcb81691515e060bca6c708d",
  "auxiliary": "ac217f070ac9625a404a56627a0461e0ca07d9f1f3d5733b389534c58af4116b",
  "frontier": "b83bdabf2e9a98ef5097517cdfa567fab891a32070c7ce22bd10aa6c5c41ffc4",
  "priorProof": "ed489fcc9944be068bbb0be3bbc38bc2802794ca3f2153d727d1e0d6539937c5",
  "wedge": "46bc9d5e5880d4295755f83cec92fb76fa4e6aa7e5b559c3462c6f8a367cd4b6",
  "assemble": "ff2f309accb26f74209059cb2e2def93a2ec8331651c8c19f231eec95e9e54b2",
  "check": "5de41180096b5e71a76750abca883f3f583273da21cad49a086a02dc900dc3c0"
}
p={}
for key,name in names.items():
    data=(artifacts/name).read_bytes()
    actual=hashlib.sha256(data).hexdigest()
    if actual!=exact_artifact_hashes[key]:
        raise RuntimeError(f"{name}: expected {exact_artifact_hashes[key]}, got {actual}")
    p[key]=data.decode()
p["sources"]=[]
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
        48,
        365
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
        old_arithmetic=chosen[2:]
    else:
        parts.append(f"namespace {namespace}")
        if namespace in {"ArithmeticCore.E.TowerArith","ArithmeticCore.PolyBounds2"}:
            parts.append("open StatementData ArithmeticCore.E")
        parts.extend(chosen)
        parts.append(f"end {namespace}")
parts += ["namespace ArithmeticCore.Roth2.Subspace2.ExponentialSums",
    "open ArithmeticCore.E.TowerArith", "variable {y n N q d t s u : ℕ}",
    *old_arithmetic, "end ArithmeticCore.Roth2.Subspace2.ExponentialSums"]
parts.extend(body_without_imports(p[name]) for name in ("priorProof","wedge","assemble","frontier","auxiliary","proof"))
parts.append(p["check"])
payload=("\n".join(parts)).encode()
expected_payload="3e5b088bde6e7747851ee653534e0661cc199f65fc7307e23f583aa7c45da530"
if len(payload)!=85005 or hashlib.sha256(payload).hexdigest()!=expected_payload:
    raise RuntimeError("The exact authored and authenticated Lean input does not match the recorded payload")
print("full literal numerical recurrence coefficient",len(payload),"bytes SHA-256",hashlib.sha256(payload).hexdigest(),flush=True)
for component in ("proof","auxiliary","frontier","priorProof","wedge","assemble","check"):
    b=p[component].encode(); print(component,len(b),hashlib.sha256(b).hexdigest(),flush=True)
subprocess.run(["lean","--stdin","--error=hasSorry","-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3"],
    input=payload,cwd=root,timeout=90,check=True)
