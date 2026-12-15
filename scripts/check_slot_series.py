"""Check the complete block power series argument of P.M01316."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLE = "abc-slot-series"
FILE = "RationalAbc/LocalEstimate/SlotSeries.lean"
MODULE = "P.M01316"
PREFIX = ".LinearSystems.Coordinates.GaussianGrid.SlotSeries"
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w112401": "GaussianGrid.SlotSeries",
    "w322504": "ValuedSpace", "w067741": "IntegerResolution", "hom": "homogeneousPart",
    "w905870": "mem_iff_degree", "w110854": "homogeneousPart_mul",
    "w616951": "homogeneousPart_one", "w274079": "singleVariable",
    "w119359": "coeff_singleVariable", "w937418": "homogeneousPart_singleVariable",
    "w599573": "Expansion", "w287917": "homogeneousPart_shift", "v122109": "one",
    "v651521": "outside_interval", "w625725": "expansion_prod",
    "w866945": "expansion_of_scaled_blocks", "w720721": "conjugate_block",
    "w822807": "zero_block", "w706167": "diagonal_triangular",
    "w649141": "diagonal_same_block", "w775305": "orthogonal",
    "w026292": "IntegerResolution.mul_eq_sum", "w355193": "IntegerResolution.mul_eq_zero",
    "w143452": "IntegerResolution.mul_eq_single", "w100972": "IntegerResolution.diagonal_block",
    "w672260": "IntegerResolution.triangular", "w385906": "IntegerResolution.diagonal_id",
    "v688623": "diagonal", "v378646": "assemble", "w061948": "ext_columns",
    "v269580": "below", "w984951": "diagonal_mul",
    "w513829": "hJ", "w681963": "inside", "w713276": "hne",
}


def body(source, prefix):
    text = source.split("open w357961.w080701 w357961.w080701.w264258\n", 1)[1]
    text = text.rsplit("end w357961.w560388.w112401", 1)[0]
    text = text.replace("M.tov747052.w775052", "M.toSubmoduleModel.endomorphismAlgebra")
    ns = prefix + PREFIX
    shared = READING + ".LinearSystems"
    return "\n".join(["noncomputable section", "open scoped BigOperators", "namespace " + ns,
                      f"open {shared} {shared}.Coordinates.GaussianGrid", rename(text, NAMES, MODULE),
                      "end " + ns, "end\n"])


def ledger(source):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for line, (kind, name) in index(MODULE, source).items():
        dest = READING + "." + rename(name, NAMES, MODULE)
        new_kind, loc = targets.pop(dest)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped slot series declarations")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check slot series ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return body(source, ISOLATED) + check.replace("EXPECTED_VALUES", "2")


SUITES = {TABLE: comparisons}
