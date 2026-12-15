"""Replay all theorems from P.M14511 in the valued-space model."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-spectral-cells"
FILE = "RationalAbc/LocalEstimate/SpectralCells.lean"
MODULE = "P.M14511"
NAMES = {
    "w084826": "preimage_eq_iUnion_fibers", "v267083": "measurableSet_preimage",
    "w253046": "summable_fiber_masses", "w927027": "cell_mono",
    "w431800": "cell_iUnion_countable", "w111619": "cell_preimage_eq_iSup_fibers",
    "w589904": "iSup_fiber_cells_eq_top", "w798268": "tendsto_val_remaining_cells",
    "w524770": "induction_on_closed_rays", "w721708": "cell_eq_of_rays",
    "w426544": "cell_Iio_eq_iSup", "w003185": "operatorImage_smul_of_ne_zero",
    "w568678": "eq_of_mul_eq_on_cover", "w211116": "mapEnd_le_of_tendsto_in_rank",
    "w839227": "commute_of_stable_range_and_kernel", "w286705": "stable_operatorImage_of_commute",
    "w457093": "stable_cells_of_stable_rays",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w043537": "FiberCells",
    "w080701": "Coordinates.GaussianGrid", "w334822": "Fibers",
    "w694147": "CompleteValuedLattice", "w420018": "MeasureLattice",
    "w067334": "cell_iInter", "w446637": "tendsto_val_iSup", "w476128": "cell_empty",
    "w600719": "cellUniv", "w644102": "cell_iUnion", "w766448": "hMeasurable",
    "w872841": "cell_mono_ae", "w950659": "valCell", "v747052": "SubmoduleModel",
    "w775052": "endomorphismAlgebra", "w322504": "ValuedSpace", "v945542": "mapEnd",
    "w588601": "mapEnd_add_le", "w245241": "mapEnd_smul_le", "w257148": "mapEnd_bot",
    "w316784": "mapEnd_mono", "w989222": "mapEnd_iSup", "v857391": "operatorRank",
    "w372272": "le_of_eventually_le_sup_of_tendsto_zero", "v825352": "operatorImage",
    "w210015": "operatorImage_le_iff_mul", "w291878": "mapEnd_le_operatorImage",
    "w305339": "operatorImage_eq_bot", "w613999": "operatorImage_mul",
    "w675749": "operatorImage_mul_le", "Stab": "Stabilizes",
}


def body(source, teaching=False):
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(stripped(source), SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check spectral cells ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
