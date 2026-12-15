"""Compare the scaled subquotient and grid projection tests, P.M08625 and P.M32697."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_grid_tensor import grid_names
from check_local_geometry import rename, stripped
from check_relative import support
from check_valued_subspaces import NAMES as VALUED_NAMES

TABLE = "abc-grid-realization"
FILE = "RationalAbc/LocalEstimate/GridRealization.lean"
SCALE_FILE = "RationalAbc/LocalEstimate/RescaleValuedSpace.lean"
MODULES = ("P.M08625", "P.M32697")
SCALE_INPUTS = (
    ("P.M29268", ((7, 39),), "end w357961.w179441"),
    ("P.M24813", ((9, 26),), "end w357961"),
)
NAMES = {
    "w115114": "measured_rescale", "w302889": "complete_rescale",
    "w625585": "iSup_ne_top_of_rescale", "w610840": "tendsto_rescale_zero",
    "v746314": "rescale", "w744236": "length_rescale",
    "w921888": "GridRealization", "w156643": "ScaledSubspace",
    "w647621": "length_lift", "w658416": "quotientByBottom", "w715461": "representative",
    "w177997": "exists_representative", "w485386": "representative_injective",
    "w289478": "tracePower", "w743766": "lift_tracePower", "w374191": "mem_tracePower",
    "w480961": "length_tracePower", "w832489": "representative_descend_matrix",
    "w931817": "exists_scaledSubspace", "w673703": "operator_ext",
    "w534050": "length_lift_upper", "w442007": "length_lift_lower",
    "w069986": "hSelected", "w666139": "projectGrid_apply_twice",
    "w778424": "projectGrid_mem", "w612514": "projectGrid_empty",
    "w971984": "mem_gridSpace_of_vanishes", "w179639": "map_mem_gridSpace_of_blocks",
    "w949258": "sum_projectGrid_fibers", "w996276": "projectGrid_eq_zero",
    "w573381": "hv",
}


def realization_names(directory):
    return grid_names(directory) | VALUED_NAMES | NAMES


def realize(archive, names, prefix):
    blocks = ["noncomputable section", "namespace " + prefix]
    if prefix == ISOLATED:
        blocks += [f"open {READING}.LinearSystems",
                   f"open {READING}.LinearSystems.Coordinates.GaussianGrid (GridProjections descend_matrix)"]
    for module, code in archive.items():
        body = rename(stripped(code), names, module)
        blocks.append(f"-- Project 11 · {module}\nsection\n{body}\nend")
    return "\n\n".join(blocks + ["end " + prefix, "end\n"])


def comparisons(directory):
    names = realization_names(directory)
    text = (ROOT / SCALE_FILE).read_text(encoding="utf-8")
    if not text.endswith(support(directory, names, SCALE_INPUTS)):
        raise ValueError("Check the rescaling definitions against P.M29268 and P.M24813")
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(FILE, archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check grid realization ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return realize(archive, names, ISOLATED) + check.replace("EXPECTED_VALUES", "3")


SUITES = {TABLE: comparisons}
