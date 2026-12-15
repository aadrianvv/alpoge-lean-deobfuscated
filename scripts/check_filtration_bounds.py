"""Replay closed step constraints, quadrature and first-moment bounds."""

import csv

import check_filtration_approximation as approximation
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, TRANSPORT

TABLE = "abc-filtration-bounds"
FILE = "RationalAbc/LocalEstimate/FiltrationBounds.lean"
MODULES = ("P.M47387", "P.M00188", "P.M81629")
NAMES = {
    "w927538": "step_smul_mem", "w481926": "ClosedStepFamily", "w399117": "jointMeasure_mixed_tails",
    "w178012": "sq_shift_mul_rel_le_dist_sq", "w936206": "exists_step_left_val_lt",
    "v763523": "iSup_mem", "v468056": "isClosed_step_constraint",
    "v720974": "zero_smul'", "w573381": "smallLeft",
    "w814509": "sum_Ioc_succ", "w188149": "sum_Ioc_differences",
    "w832597": "grid_integration_error", "w630759": "truncate_eq",
    "w847700": "norm_le_of_total_le_one", "w299680": "step_discretize_le",
    "w375817": "finite_range_discretize", "w272237": "integral_discretize",
    "w786063": "step_integral_grid_error", "w623496": "exactAtNodes",
    "w287306": "dist_translate_self", "w869930": "abs_firstMoment_sub_le",
    "w937714": "dist_subtractFirstMoment_le", "w757108": "rel_map_le",
    "w733645": "step_le_of_tendsto", "w551802": "dist_sq_le_moment_gap",
    "w813828": "dist_truncate_le_of_bounded", "w296011": "dist_truncate_le_of_le",
    "w075250": "boundedLevels_iff", "w592254": "norm_le",
    "w567045": "indicator_bound_of_pairing", "w667504": "gapContinuousLeft",
}


def inputs(directory):
    names, blocks = approximation.inputs(directory)
    archive = {m: original(directory, m) for m in approximation.MODULES}
    blocks.append(cone_source(archive, names, ISOLATED))
    return names | NAMES, blocks


def comparisons(directory):
    names, blocks = inputs(directory)
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(FILE, archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the filtration bounds ledger")
    # w927538 names the closure result here and the previously replayed
    # scaling formula for nonzero factors at both of these use sites.
    body = cone_source(archive, names, ISOLATED)
    body = body.replace("LatticeFiltration.step_smul_mem hc", "LatticeFiltration.step_smul_of_ne_zero hc")
    blocks.append(body.replace("[step_smul_mem hξ]", "[step_smul_of_ne_zero hξ]"))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "0"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
