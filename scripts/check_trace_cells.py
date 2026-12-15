"""Cell projections and their trace in a Gaussian subquotient."""

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped
from check_relative import LIFT_NAMES, LIFT_SUPPORT, NAMES, SUPPORT, support
from check_trace_operators import ACTION_NAMES, REP_NAMES, space_names


PROJECTOR_SUPPORT = (
    ("P.M07586", ((7, 14), (29, 31), (36, 44), (92, 92), (170, 170)), ""),
)
PROJECTOR_NAMES = {
    "w924329": "image_top_eq_bot_iff", "w104730": "idempotent_fixes_image",
    "w471990": "zero_on_image_of_mul_eq_zero",
}
CELL_NAMES = {
    "w356107": "exists_cell_projectors", "w739431": "ext_on_refined_cells",
    "w562478": "CellProjectors", "w755921": "hEitherSide", "w814934": "fixes_cell",
    "w356027": "kills_cell", "w752735": "projector_univ", "w106372": "projector_inter",
    "w963592": "projector_union", "w762596": "respectsCells_iff_stable",
}
TRACE_SUPPORT = (
    ("P.M32817", ((9, 15), (157, 158), (163, 186)), ""),
    ("P.M79861", ((8, 35), (50, 53), (60, 71), (74, 74)), "end w357961.w560388.w779380.w769042"),
    ("P.M09775", ((10, 17), (68, 76), (80, 82)), ""),
    ("P.M31764", ((8, 12), (65, 66), (85, 85), (89, 91), (101, 101), (165, 167)), ""),
    ("P.M17319", ((11, 30),), "end w207321\nend w357961.w560388.w779380"),
    ("P.M57609", ((3, 8), (17, 20), (130, 130)), ""),
)
TRACE_NAMES = {
    "w743428": "stabilizerPair", "w462466": "exists_action_on_quotient",
    "w769042": "InducedOperators", "w696799": "Descent", "w401587": "quotientAction",
    "v089970": "inducedOperator", "w411693": "inducedOperator_eq", "v834731": "inducedOperator_one",
    "w237600": "inducedOperator_zero", "w963817": "inducedOperator_mul", "w228837": "inducedOperator_add",
    "w949909": "image_traceTo", "w448424": "trace_le_iff", "w746122": "trace_ceiling",
    "w354963": "trace_clip", "w074632": "exists_cell_action", "w789414": "cell_action",
    "w598573": "liftBase_le_ceiling", "w427199": "traceSpace", "v159054": "traceCell",
    "v616128": "gridIndex", "w012185": "TraceInput",
}


def trace_names(directory):
    names = space_names(directory) | NAMES
    root = ROOT / "RationalAbc/LocalEstimate"

    def check(file, modules):
        if not (root / (file + ".lean")).read_text(encoding="utf-8").endswith(support(directory, names, modules)):
            raise ValueError(f"Check support declarations in {file}")

    check("RelativeModel", SUPPORT)
    names.update(LIFT_NAMES)
    check("RelativeCells", LIFT_SUPPORT)
    names.update(PROJECTOR_NAMES)
    check("CellImages", PROJECTOR_SUPPORT)
    names.update(REP_NAMES | ACTION_NAMES | CELL_NAMES | TRACE_NAMES)
    check("TraceModel", TRACE_SUPPORT)
    return names


def trace_comparisons(directory):
    def source(module):
        return original(directory, module)

    cells, trace = "P.M54727", "P.M55470"
    pairs = checked_pairs(source, "abc-trace-cells.tsv", (cells, trace))
    names = trace_names(directory)
    for component in CELL_NAMES:
        names.pop(component)
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in (cells, trace):
        parts.extend(["section", rename(stripped(source(module)), names, module), "end"])
    pairs = [pair.replace("(`w357961.w904066.", "(`RationalAbcReading.LocalGeometry.LinearSystems.Endomorphisms.")
             .replace("(`w439130.w873140.", "(`RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates.")
             for pair in pairs]
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-trace-cells": trace_comparisons}
