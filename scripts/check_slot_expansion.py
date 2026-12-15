"""P.M71116, including the digit action definitions already used in SlotTransport."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import index
from check_local_geometry import rename
from check_slot_polynomial import GRID

TABLE = "abc-slot-expansion"
FILE = "RationalAbc/LocalEstimate/SlotExpansion.lean"
SUPPORT = "RationalAbc/LocalEstimate/SlotTransport.lean"
MODULE = "P.M71116"
ACTION = {
    "w585824": "signProduct", "w506758": "digitAction", "w472139": "slotAction",
    "w229724": "digit_zero", "w963566": "digit_map", "w841286": "slot_zero", "w698757": "slot_map",
}
NAMES = {
    "w499598": "slotAlgebra", "w052395": "eval_mem_slotAlgebra", "w558256": "mem_of_blocks",
    "w091843": "digit_expansions", "w296833": "slotPolynomial_of_expansion",
    "w951938": "slotAction_eq_of_coeff", "w059339": "exists_expansion",
}
SHARED = {
    "w816164": "OppositePair", "w067741": "IntegerResolution", "w807418": "down",
    "Stab": "Stabilizes", "v122109": "one", "w768415": "stable_of_blocks",
    "w112401": "SlotSeries", "w599573": "Expansion", "v269580": "below",
    "v688623": "diagonal", "w866945": "expansion_of_scaled_blocks", "w822807": "zero_block",
    "w720721": "conjugate_block", "w984951": "diagonal_mul", "w459284": "mul_diagonal",
    "w706167": "diagonal_triangular", "w649141": "diagonal_same_block",
    "w755072": "slotMonomial", "w625725": "expansion_prod", "w005195": "η",
    "w488423": "hDigit", "w118672": "sameBelow", "w858927": "diag'", "w815567": "lower'",
    "w833695": "sign_sq", "w711678": "sign₀", "w904169": "sign₁", "w707157": "invBlock",
    "w803227": "invCoeffs",
}


def part(source, a, b):
    return "\n".join(source.splitlines()[a - 1:b])


def action_replay(source):
    # Explicitly supply the two character laws from P.M39365:305–314.
    text = part(source, 15, 22) + "\n" + part(source, 108, 111)
    text = text.replace("(L (w * 2⁻¹)).tor", "T.torus (L (w * 2⁻¹))").replace("(L 0).tor", "T.torus (L 0)")
    text = text.replace("w585824 L", "T.w585824 L").replace("w506758 L", "T.w506758 L")
    text = text.replace("w472139 L", "T.w472139 L").replace("w229724]", "T.w229724]")
    text = text.replace("theorem w841286 :", "theorem w841286 [Fact p.Prime] :")
    text = text.replace("(v879065 M)", "M.toSubmoduleModel.endomorphismAlgebra")
    # Spectral compatibility is supplied for transport. The archived
    # w698757 has an unused prime instance, elided here and in slot_map.
    maps = part(source, 24, 29) + "\n" + part(source, 116, 119)
    maps = maps.replace("{Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ)", "")
    maps = maps.replace("w520144 Φ", "operators Φ").replace("(L z).map h", "pair h (L z)")
    for name in ["w506758", "w472139"]:
        maps = maps.replace(name + " L D", "T." + name + " L D")
        maps = maps.replace(name + " (fun", "T'." + name + " (fun")
    maps = maps.replace("unfold w506758 w585824", "unfold CharacterLaws.w506758 CharacterLaws.w585824")
    maps = maps.replace("w816164.w383202 _ h", "torus_map T T' e")
    maps = maps.replace("w472139, w472139", "CharacterLaws.w472139, CharacterLaws.w472139")
    maps = maps.replace("w963566 L D h", "w963566 T T' e L D")
    return f"""section
variable {{K : Type}} [Field K] {{Ω M : ValuedSpace.{{0}} K}}
namespace CharacterLaws
variable {{C : SlotCalculus M}} (T : CharacterLaws C)
variable {{p n : ℕ}} (L : ZMod (p ^ n) → OppositePair M) (D : ℕ)
{text}
end CharacterLaws
namespace SlotTransport
variable {{C : SlotCalculus Ω}} {{C' : SlotCalculus M}} {{Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel}}
variable {{h : ValuedSpace.PreservesLength Φ}} (T : CharacterLaws C) (T' : CharacterLaws C') (e : Compatible C C' h)
include e
variable {{p n : ℕ}} (L : ZMod (p ^ n) → OppositePair Ω) (D : ℕ)
{maps}
end SlotTransport
end"""

def body(source, teaching=False):
    text = "\n".join([part(source, 31, 107), part(source, 113, 114), part(source, 120, 146)])
    text = text.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra")
    text = text.replace("M.tov747052.w775052", "M.toSubmoduleModel.endomorphismAlgebra")
    text = text.replace("(L z).w697109", "C.commutesWith (L z)")
    text = text.replace("(L z).w911999", "cancelsAt (L z)")
    text = text.replace("(L z).v688623", "C.eval (L z)")
    text = text.replace("w816164.w522434", "R.stable")
    text = text.replace("w264258.w887587", "IntegerResolution.ext_blocks")
    text = text.replace("private def w499598 :", "private def w499598 (C : SlotCalculus M) :")
    text = text.replace("w499598 L", "w499598 L C")
    text = text.replace("private theorem w052395", "include R in\nprivate theorem w052395")
    text = text.replace("private theorem w091843", "include R in\nprivate theorem w091843")
    text = text.replace("theorem w059339", "include R in\ntheorem w059339")
    text = text.replace("(L 0).w931247", "R.resolve (L 0)")
    text = text.replace("(L (w * 2⁻¹)).w931247", "R.resolve (L (w * 2⁻¹))")
    text = text.replace("fn, -, lt", "fn, lt").replace("w858927, -, w815567", "w858927, w815567")
    text = text.replace("(L 0).v780494 p D", "C.cut (L 0) p D").replace("N.v780494 p D", "C.cut N p D")
    text = text.replace("w052395 L", "w052395 R L")
    text = text.replace("(L 0).tor", "char.torus (L 0)").replace("(L (w * 2⁻¹)).tor", "char.torus (L (w * 2⁻¹))")
    text = text.replace("w816164.w808315", "CharacterLaws.torus_val")
    text = text.replace("w112401.hom", "w112401.homogeneousPart")
    text = text.replace("v897839 N D", "SlotPolynomial M (C.cut N p D)")
    text = text.replace("v897839 (L 0) D", "SlotPolynomial M (C.cut (L 0) p D)")
    for key in ["w506758", "w585824", "w229724", "w472139"]:
        text = text.replace(key + " L", "char." + key + " L")
        text = text.replace("[" + key + ",", "[CharacterLaws." + key + ",")
    text = text.replace("w091843 L D", "w091843 char R L D")
    text = text.replace("theorem w951938", "omit [Fact p.Prime] in\ntheorem w951938")
    variables = """variable {C : SlotCalculus M} (char : CharacterLaws C) (R : ResolutionLaws C)
variable {p n : ℕ} (L : ZMod (p ^ n) → OppositePair M) (D : ℕ)"""
    return variables + "\n\n" + rename(text, SHARED | ACTION | NAMES if teaching else SHARED, MODULE)


def target(key, teaching):
    suffix = (ACTION | NAMES)[key] if teaching else key
    if key in ("w963566", "w698757"):
        return GRID + ".SlotTransport." + suffix
    if key in ACTION:
        return GRID + ".CharacterLaws." + suffix
    return GRID + "." + suffix


def ledger(source):
    targets = {}
    for file in (SUPPORT, FILE):
        for loc, (kind, name) in index(file, (ROOT / file).read_text()).items():
            targets[name] = (kind, loc, file)
    for line, (kind, name) in index(MODULE, source).items():
        dest = target(name.split(".")[-1], True)
        new_kind, loc, file = targets.pop(dest)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=file,
                   reading_line=loc)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check slot expansion ledger")
    names = [(target(r["source_name"].split(".")[-1], False), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return "\n".join(["noncomputable section", "namespace " + GRID, action_replay(source),
                      "variable {K : Type} [Field K] {M : ValuedSpace.{0} K}",
                      body(source), "end " + GRID, "end", CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
