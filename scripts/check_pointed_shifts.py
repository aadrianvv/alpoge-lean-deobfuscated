"""Compare elementary shift and grid operators used in the pointed lift."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_relative import NAMES
from check_relative_kernel import KERNEL_NAMES
from check_trace_grid import GRID_NAMES
from check_trace_polynomials import operator_names
from check_witt_lift_data import NAMES as WITT_NAMES


SHIFT_NAMES = {
    "w611122": "ShiftLemmas", "w373096": "exists_polynomial_map",
    "v059528": "monomial_basis_of_kernel", "w231040": "disjointSupports",
    "w864581": "commute_of_degree_span", "v185175": "map_monomial",
    "w150651": "dualWeight_eq_sum", "w580878": "dualWeight_eq_of_indicators",
    "w612514": "project_empty", "w099272": "project_mul_of_mem",
    "w702828": "project_mul_of_notMem", "w594886": "mul_project_congr",
    "w947037": "zero_of_zero_blocks", "w711379": "shift_block",
    "w235241": "project_mul_of_mapsTo", "w000487": "project_mul_of_disjoint",
    "w766450": "image_le_of_mapsTo", "v687374": "mapsToSubmodule",
    "w174628": "zeroBlock", "w398187": "mem_zeroBlock",
}


def shifts(directory):
    def source(module):
        return original(directory, module)

    modules = ("P.M42264", "P.M83421")
    names = validate_model(directory) | NAMES | KERNEL_NAMES | WITT_NAMES | GRID_NAMES
    pairs = checked_pairs(source, "abc-pointed-shifts.tsv", modules)
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in modules:
        # Use P.M62172 in the elimination namespace, through the equivalence
        # of its operator representation with the local geometric model.
        text = operator_names(rename(stripped(source(module)), names, module))
        text = text.replace("h.v796371 I J", "((WittCoordinates.operatorRepresentation_iff_elimination "
                            "(p := p) (K := K) t).mp h).coefficients_commute I J")
        parts.extend(["section", text, "end"])
    pairs = [pair.replace("(`w357961.w560388.w779380.",
                          "(`RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.")
             for pair in pairs]
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-pointed-shifts": shifts}
