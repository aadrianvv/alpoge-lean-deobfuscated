import os,sys,hashlib,json,subprocess
from pathlib import Path
root=Path(os.environ["PRIME_ERROR_EDITION_ROOT"])
artifacts=Path(os.environ["PRIME_ERROR_ARTIFACTS"])
names={
    "proof":("Proof.lean","1022ba6cbfc94e08bff65fbc34cb0316d62285a674d1cd9cd6757cf0b63171ef"),
    "check":("ReplayTail.lean","8dfeafa21129623fe84769438fce4c62ac6bec44b0072cb45f65b4338b859d0e"),
}
p={"sources":[]}
for key,(name,expected) in names.items():
    data=(artifacts/name).read_bytes()
    if hashlib.sha256(data).hexdigest()!=expected:
        raise RuntimeError(f"{name}: wrong authored SHA-256")
    p[key]=data.decode()
plan=[
  {
    "path": "Edition/P/Arithmetic/C/ConstantTupleRuleSystemConstruction.lean",
    "expected": "f0810725aab929974f74f90563ae8709fba8a840",
    "ns": "ArithmeticCore.ConstantTuple2",
    "span": [
      [
        16,
        19
      ]
    ],
    "opens": []
  },
  {
    "path": "Edition/P/PrimeSelection/U/UniformPrimeSelectionReductions.lean",
    "expected": "26d1def863bbb54eabfd61ca6ae7967985500d8a",
    "ns": "ArithmeticCore.PrimeBounds",
    "span": [
      [
        15,
        15
      ]
    ],
    "opens": []
  },
  {
    "path": "Edition/P/PolynomialCriteria/E/ExplicitPrimeSelectionRadicalCutoffs.lean",
    "expected": "2bbaa381752935750d92ca17cd54e66a115c724b",
    "ns": "ArithmeticCore.AbcCriteria",
    "span": [
      [
        13,
        13
      ]
    ],
    "opens": []
  },
  {
    "path": "Edition/P/Arithmetic/T/TowerConstantNumericalBounds.lean",
    "expected": "62d7c7006a9163ad0eacc67ebc04454e64449676",
    "ns": "ArithmeticCore.ConstantTuple2",
    "span": [
      [
        62,
        71
      ]
    ],
    "opens": []
  },
  {
    "path": "Edition/P/Arithmetic/A/AmplificationFactorScaleEstimates.lean",
    "expected": "7995115cf5f95849a4e987e2cf098909f17f5e56",
    "ns": "ArithmeticCore.ConstantTuple2.Sized2",
    "span": [
      [
        46,
        61
      ]
    ],
    "opens": []
  },
  {
    "path": "Edition/P/Arithmetic/U/UniformCoordinateVanishingFromLengths.lean",
    "expected": "789c1fe2b8289104a6f8b0a09df60636ef413935",
    "ns": "ArithmeticCore.PrimeBounds",
    "span": [
      [
        131,
        170
      ]
    ],
    "opens": [
      "open ConstantTuple2",
      "open ConstantTuple2.Sized2 (quartic_sum_le_two_mul_add_two_pow_four geometric_factor_le_pow)"
    ]
  }
]
for source in plan:
    body=(root/source["path"]).read_bytes().decode()
    p["sources"].append(dict(source,body=body))
def body_without_imports(s):
    return "\n".join(l for l in s.split("\n") if not l.startswith("import "))
parts=["""import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
"""]
for source in p["sources"]:
    key,expected,namespace,spans=source["path"],source["expected"],source["ns"],source["span"]
    b=source["body"].encode()
    got=hashlib.sha1((f"blob {len(b)}"+"\0").encode()+b).hexdigest()
    if got!=expected: raise RuntimeError(f"{key}: expected {expected}, got {got}")
    parts += [f"/- {key} {got}; selection {spans} -/",f"namespace {namespace}",*source["opens"]]
    chosen=source["body"].split("\n")
    parts += ["\n".join(chosen[a-1:b]) for a,b in spans]
    parts.append(f"end {namespace}")
parts += [body_without_imports(p["proof"]),p["check"]]
payload=("\n".join(parts)).encode()
print("authenticated prime-selection error budgets",len(payload),"bytes SHA-256",hashlib.sha256(payload).hexdigest(),flush=True)
for component in ("proof","check"):
    b=p[component].encode(); print(component,len(b),hashlib.sha256(b).hexdigest(),flush=True)
if len(payload)!=15401 or hashlib.sha256(payload).hexdigest()!="f6b85462d894a628e6dfe23b12cae5bead7e180f47696ed1d7fcba6c7698cc3a":
    raise RuntimeError("The exact authored and authenticated Lean input does not match the recorded payload")
subprocess.run(["lean","--stdin","--error=hasSorry","-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3"],
    input=payload,cwd=root,timeout=90,check=True)
