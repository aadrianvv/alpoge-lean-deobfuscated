"""Replay both theorems of P.M64368 on concrete one-slot operations."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import index
from check_local_geometry import rename
from check_slot_polynomial import GRID

TABLE = "abc-slot-motion"
FILE = "RationalAbc/LocalEstimate/SlotMotion.lean"
MODULE = "P.M64368"
PREFIX = GRID + ".SlotTransport"
NAMES = {"w494212": "approximation_of_bounds", "w811536": "eventual_slot"}
SHARED = {
    "w816164": "OppositePair", "w807418": "down", "w692588": "defect",
    "w803227": "invCoeffs", "w067924": "commutes", "w006465": "stable",
    "w520144": "operators", "w284285": "line", "w139080": "defect", "w140472": "point",
}
VARS = """variable {p m : ℕ} [Fact p.Prime] {Ω M : ValuedSpace.{0} (PrimeFieldClosure p)}
  {C : SlotCalculus Ω} {C' : SlotCalculus M}
  (T : CharacterLaws C) (T' : CharacterLaws C')"""


def body(source, teaching=False):
    text = source[source.index("private theorem w494212"):source.index("end w357961.w560388")]
    # Move from units acting on filtrations to their two step inequalities.
    text = text.replace("w623087 (w287216 (", "MovesSteps (").replace(" • (L 0).up)", " (L 0).up")
    text = text.replace("tov747052", "toSubmoduleModel")
    text = text.replace("(h : w322504.w289513 Φ)", "(h : PreservesLength Φ)\n    (compat : Compatible C C' h) (expand : HasSlotExpansions T')")
    text = text.replace("w891323 ", "SlotApproximation ").replace("(fun z => (L z).map h)", "(fun z => pair h (L z))")
    text = text.replace("Nonempty (SlotApproximation (fun", "Nonempty (SlotApproximation C' (fun")
    text = text.replace("w059339 ", "expand ").replace("w169362 h", "mapUnitFiltration Φ (h Unit)")
    text = text.replace("w472139 L", "T.slotAction L").replace("w472139 ", "T'.slotAction ")
    text = text.replace("w841286 ", "T'.slot_zero ").replace("w088271 h", "moves_steps h")
    text = text.replace("w698757 L D h", "slot_map T T' compat L D")
    text = text.replace("w166058, ", "")
    # The projected block carries the common negative half and both
    # bounds. SlotTransport.pair maps both filtrations via the same Φ.
    text = text.replace("w248723 m Ω κ", "BlockMotion T m")
    text = text.replace("SlotApproximation (n := m + 1)", "SlotApproximation (n := m + 1) C'")
    text = text.replace("(X.w284285 z).map h", "pair h (X.w284285 z)")
    text = text.replace("w494212 X.w284285 (fun z => (X.w152944 z).trans (X.w152944 0).symm) h",
                        "w494212 T T' X.w284285 X.same_down h compat expand")
    return rename(text, SHARED | NAMES if teaching else SHARED, MODULE).strip()


def ledger(source):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for line, (kind, name) in index(MODULE, source).items():
        dest = PREFIX + "." + NAMES[name.split(".")[-1]]
        new_kind, loc = targets.pop(dest)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=FILE,
                   reading_line=loc)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check one-slot transport ledger")
    pairs = ",\n    ".join(f"(`{PREFIX}.{r['source_name'].split('.')[-1]}, `{r['reading_name']})" for r in rows)
    return "\n".join(["noncomputable section", "open Filter", "namespace " + PREFIX,
                      "open ValuedSpace", VARS, body(source), "end " + PREFIX, "end",
                      CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
