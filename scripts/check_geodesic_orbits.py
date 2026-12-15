"""Replay the fixed-point and finite orbit estimates with all geometric inputs."""

import csv

from check_abc import ROOT, original
from check_geodesic_means import (GEODESICS, MODULES as MEANS, NAMES as MEAN_NAMES,
                                  LIFTS, ISOLATED, block, compare, index, source_block,
                                  translate)

TABLE = "abc-geodesic-orbits"
FILE = "RationalAbc/Lifts/GeodesicOrbits.lean"
MODULES = ("P.M96164", "P.M64211", "P.M86073")
NAMES = MEAN_NAMES | {
    "w442789": "exists_invariant_center", "w112245": "dist_sq_le_sup",
    "w545414": "exists_fixedPoint_in_closedConvex", "w928693": "exists_fixedPoint_of_bounded_orbit",
    "w642648": "closedConvex_fixedPoints", "w304316": "orbit_barycenter_eq_projection",
    "w260941": "mean_weight_mem_unit_interval", "w562676": "inductiveMean_succ",
    "w687953": "inductiveMean_congr", "w052058": "reciprocal_bound_step",
    "w860143": "dist_geodesic_sq_le_of_pythagorean",
    "w086645": "closedConvex_fixedPoints_of_finite_group",
    "w636814": "dist_smul_projection", "w313230": "sum_orbit_variance",
    "w852607": "sum_orbit_geodesic_dist_sq_le", "w547002": "inductiveOrbitMean",
    "w286519": "inductiveOrbitMean_snoc", "w885225": "average_orbit_error_sq_le",
}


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


def prerequisites(directory):
    blocks = [source_block(original(directory, m), m) for m in GEODESICS]
    blocks.extend(block(original(directory, m), m, ISOLATED) for m in MEANS)
    return blocks


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the geodesic orbits ledger")
    blocks = prerequisites(directory)
    blocks.extend(block(code, m, ISOLATED, NAMES) for m, code in archive.items())
    return "\n".join(["noncomputable section", *blocks, "end", compare(rows)])


SUITES = {TABLE: comparisons}
