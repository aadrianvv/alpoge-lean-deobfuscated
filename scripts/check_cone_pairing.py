"""Compare all 96 statements of the cone pairing and doubled-midpoint chapters."""

import csv

from check_abc import ROOT, original
from check_geodesic_estimates import MODULES as ESTIMATES, estimate_block
from check_geodesic_means import ISOLATED, LIFTS, block, compare, index, source_block, translate
from check_geodesic_orbits import (MODULES as ORBITS, NAMES as ORBIT_NAMES, prerequisites)

TABLE = "abc-cone-pairing"
FILES = ("MetricCone", "ConeAlgebra", "ConePairing")
MODULES = ("P.M50574", "P.M19347", "P.M07101", "P.M10674")
NAMES = ORBIT_NAMES | {
    "w539883": "ConeProof", "v171606": "smul_zero", "w603083": "coneNorm_nonneg",
    "w986523": "coneNorm_zero", "w889675": "coneNorm_smul", "w044525": "coneInner_comm",
    "w206583": "coneInner_self", "w087532": "coneInner_zero_right",
    "w468558": "coneInner_zero_left", "v758105": "dist_sq_eq",
    "w620398": "eq_of_norm_sq_sum_le_twice_pairing", "v984805": "continuous_scale",
    "w691653": "coneInner_smul_both",
    # Here the action scales distances and need not be isometric.
    "w773943": "scale_geodesic", "w470549": "geodesic_ray",
    "w976422": "geodesic_zero_left", "w882528": "mul_coneInner_le_smul",
    "w770873": "coneInner_smul_left_of_le_one", "w126598": "coneInner_smul_left",
    "w659468": "coneInner_smul_right", "w335579": "coneInner_scale_pair",
    "w900554": "nonpos_of_bounded_multiples", "w135531": "geodesicallyConcave_coneInner",
    "w053076": "coneNorm_geodesic_sq", "w661912": "box_comm",
    "w828581": "coneInner_add_le_box", "w909958": "coneNorm_box_sq",
    "w933315": "dist_box_le", "w319931": "coneInner_self_box",
    "w809199": "dist_self_box", "w097848": "coneInner_four_point_bound",
    "w327532": "continuous_box", "w966426": "eq_box_of_coneNorm_le_of_coneInner",
    "w106394": "eq_box_of_coneNorm_sq_le_of_coneInner", "w658576": "smul_box",
    "w224828": "box_smul_add", "w360789": "box_zero", "w918220": "geodesic_eq_box",
    "w275848": "coneInner_translate", "w752517": "translate_twice",
    "w627611": "antitone_dist_translate", "w172238": "sum_coneInner_le_partialBoxSum",
    "w629692": "inductiveMean_eq_scaled_partialBoxSum", "w832142": "box_assoc_of_flat",
    "w303733": "projection_pairing", "w040662": "sum_weighted_dist_sq",
    "w142297": "barycenter_pairing", "w853980": "squaredDistanceLimit_radial",
    "v039638": "dist_scale", "v720974": "zero_scale", "w196176": "coneNorm_eq_zero",
    "w248048": "abs_coneInner_le", "w491093": "continuous_coneInner",
    "w723331": "isometry_coneInner", "v084743": "box_assoc", "w305512": "zero_box",
    "w275544": "mid_eq_half_smul_box", "w000746": "coneInner_sub_le",
    "w366186": "abs_coneInner_sub_le", "w191633": "map_box_of_preserved_distance",
    "w051577": "geodesicallyConvex_of_scale_box", "w701848": "box_mem_of_convex_scale",
    "w520121": "radial_ray",
}


def source_rows(archive):
    targets = {}
    for file in FILES:
        path = f"RationalAbc/Lifts/{file}.lean"
        for line, item in index(path, (ROOT / path).read_text(encoding="utf-8")).items():
            targets[item] = path, line
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = translate(name, module, LIFTS, NAMES)
            path, loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=path,
                       reading_line=loc)


def geometry_blocks(directory):
    blocks = prerequisites(directory)
    blocks.append(source_block(original(directory, "P.M70436"), "P.M70436"))
    blocks.extend(block(original(directory, m), m, ISOLATED, ORBIT_NAMES) for m in ORBITS)
    blocks.extend(estimate_block(original(directory, m), m, ISOLATED) for m in ESTIMATES)
    return blocks


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the cone pairing ledger")
    blocks = geometry_blocks(directory)
    blocks.extend(block(code, m, ISOLATED, NAMES) for m, code in archive.items())
    return "\n".join(["noncomputable section", *blocks, "end", compare(rows)])


SUITES = {TABLE: comparisons}
