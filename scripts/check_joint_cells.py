"""Check the Stone space construction and common coordinates for opposite filtrations."""

import csv

import check_cell_filtrations as cells
from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT

TABLE = "abc-joint-cells"
FILE = "RationalAbc/LocalEstimate/JointCells.lean"
MODULES = ("P.M52006", "P.M71133", "P.M86611", "P.M64333", "P.M56375")
NAMES = {
    "w748590": "JointCells", "w947144": "StonePoint", "v487102": "basicSet",
    "w308820": "basicSet_top", "w792494": "basicSet_bot", "w780862": "basicSet_mono",
    "w869814": "basicSet_sup", "w153028": "basicSet_inf", "w524932": "basicSet_compl",
    "w318796": "basicSet_sdiff", "w828142": "exists_mem_basicSet_of_antitone",
    "w886065": "eq_bot_of_basicSet_empty", "w422568": "le_of_basicSet_subset",
    "w765165": "basicSet_injective", "w176239": "isSetRing_range_basicSet",
    "w534164": "measurableSet_basicSet", "w671793": "exists_measure_of_finite_content",
    "w112731": "exists_measure_of_valuation", "w187006": "eq_of_basicSet_ae_eq",
    "w951503": "ae_eq_basicSet", "w976293": "exists_cell_model_of_boolean_algebra",
    "w267311": "hAnti", "v088131": "SplittingPair", "w590801": "split_iff_val_add",
    "v089270": "le_complement_of_disjoint", "w252814": "complement_unique",
    "v034485": "complement_antitone", "v594710": "sup_inf_distrib",
    "v467638": "inf", "v479243": "sup", "v258959": "iSup_of_monotone",
    "v499040": "splittingElements", "w565072": "iInf_mem_of_antitone",
    "w074174": "exists_cell_model_of_closed_sublattice",
    "w050485": "iInf_step_of_tendsto_lt", "w699478": "iSup_step_of_tendsto_gt",
    "w726957": "iInf_step_rat", "w208349": "iInf_step_nat", "w173000": "iSup_step_neg_nat",
    "w946447": "step_mem_splittingElements", "w137849": "cell_iInter_countable",
    "w300245": "measure_zero_of_cell_bot", "w013800": "cell_eq_of_isCompl",
    "w025894": "exists_ereal_rep", "w247468": "exists_real_rep",
    "w385773": "cell_neg_eq_opposite_step", "w957648": "exists_joint_cells",
    "w502884": "hClosed", "w979995": "negativeStep", "w535298": "hMeasLevel",
    "w852575": "hMeasReal", "w095080": "memLp_of_cell_eq_step",
    "w918359": "exists_Lp_of_cell_eq_steps", "w638511": "exists_coordinate_Lp",
    "w481693": "exists_Lp_isometry",
}


def named(module, code):
    if module == "P.M52006":
        code = code.replace("instance : MeasurableSpace", "instance instStoneMeasurable : MeasurableSpace")
    if module == "P.M86611":
        code = code.replace("h.w023243", "h.cancelsOnIndicator_iff_split")
    if module == "P.M56375":
        code = code.replace("w911999 (", "CancelsOnIndicator (")
        code = code.replace("w990904", "hSplit")
        code = code.replace("h.w957648", "w469112.w957648 h")
    return code.replace("w560912.w911999", "w560912.CancelsOnIndicator")


def joint_source(archive, names, prefix):
    body = cone_source(archive, names, prefix)
    if prefix == ISOLATED:
        body = body.replace("open RationalAbcReading.Lifts", f"open RationalAbcReading.Lifts {READING}.LinearSystems")
        body = body.replace("namespace LatticeFiltration\n", f"namespace LatticeFiltration\nopen {READING}.LinearSystems.LatticeFiltration\n")
    return body


def comparisons(directory):
    names = cells.inputs(directory)[0] | NAMES
    archive = {m: named(m, original(directory, m)) for m in MODULES}
    rows = list(source_rows(FILE, archive, names))
    for row in rows:
        if row["source_name"].endswith(".w074174."):
            # The index includes the trailing dot of an explicit .{u} binder.
            row["source_name"] = row["source_name"][:-1]
            row["reading_name"] = row["reading_name"][:-1]
        if row["kind"] == "instance" and row["source_module"] == "P.M52006":
            row["source_name"] = "w357961.w748590.<anonymous:69>"
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check joint cells ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return joint_source(archive, names, ISOLATED) + check.replace("EXPECTED_VALUES", "4")


SUITES = {TABLE: comparisons}
