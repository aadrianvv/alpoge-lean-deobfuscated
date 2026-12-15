"""Compare the ray, Boolean cube and inductive-mean bounds with the archive."""

import csv

from check_abc import ROOT, original
from check_geodesic_means import ISOLATED, LIFTS, block, compare, index, translate
from check_geodesic_orbits import MODULES as ORBITS, NAMES as ORBIT_NAMES, prerequisites

TABLE = "abc-geodesic-estimates"
FILE = "RationalAbc/Lifts/GeodesicEstimates.lean"
MODULES = ("P.M98918", "P.M14695", "P.M58648", "P.M29940")
NAMES = ORBIT_NAMES | {
    "w333742": "squaredDistanceQuotient", "w098658": "squaredDistanceLimit_eq_of_tendsto",
    "w011339": "isometry_squaredDistanceLimit", "w796493": "tendsto_const_div_twice",
    "w760464": "squaredDistanceLimit_origin", "w590403": "isGeodesicRay_const",
    "w050269": "squaredDistanceLimit_const", "w697668": "dist_from_origin",
    "w660717": "point_on_segment", "w049265": "corrected_quotient_antitoneOn",
    "w598568": "corrected_quotient_lower_bound", "w881442": "hTriangle",
    "w556342": "quotient_tendsto_and_bound", "w071807": "tendsto_squaredDistanceQuotient",
    "w402216": "dist_sq_at_one_le", "w355450": "limit_difference_sub_le",
    "w755497": "abs_limit_difference_sub_le", "w520789": "abs_limit_sub_le",
    "w139259": "continuous_squaredDistanceLimit", "w555911": "squaredDistanceLimit_reparam",
    "w474137": "hξReal", "w498186": "geodesicallyConcave_squaredDistanceQuotient",
    "w472059": "concave_squaredDistanceLimit", "w692470": "cubeDiagonalSum",
    "w693195": "cubeEdgeSum", "w109419": "cubeFace", "w170246": "sum_split_first_bit",
    "w708552": "sum_flip_all_bits", "w047164": "flip_cons",
    "w299179": "cubeDiagonalSum_eq", "w547965": "cubeEdgeSum_succ",
    "w695284": "cubeDiagonalSum_succ_le", "w555814": "cubeDiagonalSum_le_cubeEdgeSum",
    "w118672": "flip_empty", "w499501": "projection_sq_estimate",
    "w265641": "cube_inequality", "w837217": "inductiveMean_orbit_error_bound",
    "w820849": "projection_inter_sq_le", "w561878": "geodesicallyConcave_squaredDistanceLimit",
    "w813468": "dist_metricProjection_sq_le", "w042361": "dist_inductiveMean_le",
    "w570199": "hPrevious", "w134811": "inductiveMean_mem",
    "w724632": "isometry_inductiveMean", "w474567": "inductiveMean_error_sq_le",
}


def estimate_block(code, module, prefix):
    if module == "P.M98918":
        # The positive parameters in the antitonicity proof are set memberships.
        start, sep, tail = code.partition("  intro s hs t ht hst")
        tail = tail.replace(": (0 : ℝ) < s := hs", ": (0 : ℝ) < s := mem_Ioi.mp hs", 1)
        tail = tail.replace(": (0 : ℝ) < t := ht", ": (0 : ℝ) < t := mem_Ioi.mp ht", 1)
        code = start + sep + tail
        code = code.replace("h.w049265 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos)",
                            "h.w049265 n (mem_Ioi.mpr (lt_max_of_lt_right one_pos)) "
                            "(mem_Ioi.mpr (lt_max_of_lt_right one_pos))")
        code = code.replace("h.w049265 n ht (ht.trans_le hs)", "h.w049265 n (mem_Ioi.mpr ht) (mem_Ioi.mpr (ht.trans_le hs))")
    return block(code, module, prefix, NAMES)


def source_rows(archive):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: i for i, item in index(FILE, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = translate(name, module, LIFTS, NAMES)
            loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the geodesic estimates ledger")
    blocks = prerequisites(directory)
    blocks.extend(block(original(directory, m), m, ISOLATED, ORBIT_NAMES) for m in ORBITS)
    blocks.extend(estimate_block(code, m, ISOLATED) for m, code in archive.items())
    return "\n".join(["noncomputable section", *blocks, "end", compare(rows)])


SUITES = {TABLE: comparisons}
