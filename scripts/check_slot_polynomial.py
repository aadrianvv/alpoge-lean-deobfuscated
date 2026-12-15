"""Replay all of P.M13836, with the cut operators of P.M61352 explicit."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-slot-polynomial"
FILE = "RationalAbc/LocalEstimate/SlotPolynomial.lean"
MODULE = "P.M13836"
GRID = READING + ".LinearSystems.Coordinates.GaussianGrid"
SLOTS = {
    "w704041": "homogeneousActions", "w248357": "monomial_mem_homogeneousActions",
    "w216629": "one_mem_homogeneousActions", "w263011": "mul_mem_homogeneousActions",
    "w374477": "prod_mem_homogeneousActions", "v782549": "slotCoordinate",
    "w816961": "liftSlotIndex", "w192187": "ev_liftSlotIndex", "w840700": "slotDegree_liftSlotIndex",
    "w312987": "homogeneous_of_slot",
}
SHARED = {
    "w846893": "WittCoordinates", "w300491": "CoordinateFamily",
    "v174850": "WittMultiIndex", "v973332": "Coordinate", "w088082": "slotDepth",
    "w646443": "PrimeFieldClosure", "w731930": "slotDegree", "w165243": "evaluateAction",
    "val": "operatorValue", "w755072": "slotMonomial", "v897839": "SlotPolynomial",
    "w322504": "ValuedSpace", "w803227": "co'", "w513829": "hJ",
}


def support(directory):
    text = original(directory, "P.M61352", (29, 37))
    text = text.replace("(N : w816164 M) (D : ℕ)", "(M : ValuedSpace.{0} K) (cut : ℤ → v879065 M)")
    text = text.replace("N.v780494 p D", "cut")
    text = text.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra")
    return rename("variable {K : Type} [Field K]\n" + text, SHARED, "P.M61352")


def body(source, teaching=False):
    text = stripped(source).split("namespace w357961.w560388.w779380\n", 1)[1]
    text = text.rsplit("end w357961.w560388.w779380", 1)[0]
    text = text.replace("_root_.w357961.w560388.v897839.w312987", "w312987")
    text = text.replace("{N : w816164 M} {D : ℕ}", "{cut : ℤ → v879065 M}")
    text = text.replace("v897839 N D", "v897839 M cut").replace("N.v780494 p D", "cut")
    text = text.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra")
    return rename(text, SHARED | SLOTS if teaching else SHARED, MODULE).strip()


def ledger(source):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for line, (kind, name) in index(MODULE, source).items():
        name = name.split("_root_.")[-1]
        target = GRID + "." + SLOTS[name.split(".")[-1]]
        new_kind, loc = targets.pop(target)
        if kind != new_kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=loc)


def comparisons(directory):
    if support(directory) not in (ROOT / FILE).read_text():
        raise ValueError("Check slot polynomial interface against P.M61352:29–37")
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check slot polynomial ledger")
    pairs = ",\n    ".join(f"(`{GRID}.{r['source_name'].split('.')[-1]}, `{r['reading_name']})" for r in rows)
    return "\n".join(["noncomputable section", "open scoped BigOperators",
                      "namespace " + GRID, body(source), "end " + GRID, "end",
                      CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
