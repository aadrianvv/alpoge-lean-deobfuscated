"""Compare the construction and localization of the graded action on the scaled subspace."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_grid_coefficients import coefficient_names
from check_grid_realization import realization_names
from check_local_geometry import rename, stripped
from check_trace_polynomials import operator_names

TABLE = "abc-grid-blocks"
FILE = "RationalAbc/LocalEstimate/GridBlocks.lean"
MODULES = ("P.M78226", "P.M19940")
NAMES = {
    "w556636": "evaluateBox_sub", "w611447": "eq_of_evaluateBox",
    "w952198": "evaluateBox_applyEnd", "w524540": "evaluateBox_mem",
    "w784349": "coeff_mem_gridSpace", "w135772": "projection_apply",
    "w238530": "shiftedDegree", "w881665": "projection_apply_fiber",
    "w269995": "shiftedDegree_bounds", "w435265": "exists_inducedGrid",
    "v814805": "RealizesAction", "w454723": "rep_projection",
    "w752993": "exists_inducedCoefficients", "w237794": "exists_gradedAction",
    "w118672": "hFiber", "w513829": "hOutside",
    "v616541": "rep_mem_fiber", "w575121": "le_lift", "w380272": "lift_le",
}


def block_names(directory):
    return realization_names(directory) | coefficient_names(directory) | NAMES


def blocks_source(archive, names, prefix):
    blocks = ["noncomputable section", "namespace " + prefix]
    if prefix == ISOLATED:
        shared = READING + ".LinearSystems"
        grid = shared + ".Coordinates.GaussianGrid"
        blocks += [f"open {shared}", f"open {grid}",
                   f"open {grid}.GridRealization (ScaledSubspace mem_gridSpace_iff "
                   "projectGrid_mem projectGrid_apply_twice projectGrid_eq_zero projectGrid_empty "
                   "sum_projectGrid_fibers mem_gridSpace_of_vanishes map_mem_gridSpace_of_blocks)"]
    for module, code in archive.items():
        body = operator_names(rename(stripped(code), names, module))
        if prefix == ISOLATED:
            body = body.replace("WittCoordinates.", shared + ".Coordinates.WittCoordinates.")
        blocks.append(f"-- Project 11 · {module}\nsection\n{body}\nend")
    return "\n\n".join(blocks + ["end " + prefix, "end\n"])


def comparisons(directory):
    names = block_names(directory)
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(FILE, archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the graded action ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return blocks_source(archive, names, ISOLATED) + check.replace("EXPECTED_VALUES", "1")


SUITES = {TABLE: comparisons}
