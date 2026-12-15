"""Replay the filtration quotient estimates, including the three private integral lemmas."""

import csv

import check_filtration_approximation as approximation
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, TRANSPORT

TABLE = "abc-quotient-metric"
FILE = "RationalAbc/LocalEstimate/QuotientMetric.lean"
MODULE = "P.M83693"
NAMES = {
    "w860702": "QuotientMetric",
    "w728865": "shiftedRelativeIntegral_le_add",
    "w655465": "integral_le_add",
    "w214442": "dist_sq_eq_both_integrals",
    "w160574": "dist_sq_le_of_relative_bounds",
    "w586418": "relative_le_quotient_add",
    "w137764": "dist_le_quotient_add",
    "w169560": "box_defect_sq_le",
    "w525881": "dist_geodesic_left", "w038080": "dist_geodesic_right",
    "w283495": "cn_mid", "w281695": "geodesic", "v039638": "dist_smul",
    "w305471": "close", "w994276": "contract", "w755921": "half",
}


def comparisons(directory):
    names, blocks = approximation.inputs(directory)
    # Only the cutoff file from the approximation suite is imported here.
    blocks.append(cone_source({"P.M26432": original(directory, "P.M26432")}, names, ISOLATED))
    names |= NAMES
    archive = {MODULE: original(directory, MODULE)}
    rows = list(source_rows(FILE, archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the quotient metric ledger")
    blocks.append(cone_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "0"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
