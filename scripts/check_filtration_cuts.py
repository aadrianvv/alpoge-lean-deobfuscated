"""Replay all four lemmas of P.M49463 in the shared filtration model."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-filtration-cuts"
FILE = "RationalAbc/LocalEstimate/FiltrationCuts.lean"
MODULE = "P.M49463"
NAMES = {
    "w581649": "integrableOn_mul_tail", "w123700": "val_iSup_le_tsum",
    "w516254": "split_step_strict_complement", "w832482": "summable_sq_floor_masses",
}
SHARED = {
    "w357961": "LinearSystems", "w560912": "LatticeFiltration", "w694147": "CompleteValuedLattice",
    "w919496": "ValuedLattice", "w880964": "IsOpposite", "w911999": "CancelsOnIndicator",
    "v008408": "distribution", "w023243": "cancelsOnIndicator_iff_split",
    "w088851": "eq_of_le_of_val_le", "w157497": "exists_finset_val_iSup_lt",
    "w181751": "val_inf_sub_le_of_le", "w212221": "distribution_Ici", "w292617": "memLp_two_id",
    "w391512": "valuation_sup_add_inf", "w472769": "val_mono", "w497637": "isCompl_iSup",
    "w919790": "val_nonneg", "w945007": "tendsto_val_step_left",
    "w236555": "noAtoms", "w766448": "hMeasurable", "w821279": "disjoint",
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
            raise ValueError("Check filtration cuts ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
