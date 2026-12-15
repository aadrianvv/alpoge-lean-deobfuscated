"""Verify the real and two-variable Gaussian mgf arguments from the source."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped

TABLE = "abc-gaussian-combinations"
FILE = "RationalAbc/LocalEstimate/GaussianCombinations.lean"
MODULES = ("P.M78890", "P.M01807")
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "v878938": "GaussianLaws",
    "w383932": "le_measureReal_Ici_of_lt", "w165012": "measure_ext_of_tail_sandwich",
    "w863170": "map_eq_of_mgf", "w953428": "pairMGF", "w774012": "HasExponentialMoments",
    "w536217": "hasExponentialMoments_of_marginals",
    "w578876": "analyticOnNhd_pairMGF_line", "w464246": "hAnalytic",
    "w613506": "pairMGF_eq_of_positive_quadrant", "w305471": "hNearZero",
    "w551483": "measure_ext_of_pairMGF_pos", "w010032": "triangularGaussian",
    "w688907": "integral_exp_mul_standardGaussian", "w135658": "exp_triangular",
    "w709638": "hasExponentialMoments_triangularGaussian",
    "w921586": "pairMGF_triangularGaussian", "w404325": "integral_sq_gaussian",
    "w144996": "gaussian_map_scale", "v554432": "memLp_of_gaussian",
    "w691042": "integral_sq_of_gaussian", "w413691": "integrable_exp_mul_of_gaussian",
    "v300845": "integral_exp_of_gaussian", "w950330": "integral_sq_sum",
    "w821310": "gaussian_pair_of_nonnegative", "w016255": "mgfPositive",
    "w555940": "mgfEverywhere", "w573381": "hLaw", "w766448": "hMeasurable",
    "w776436": "exists_gaussian_of_nonnegative", "w946560": "gaussian_linear_combination",
}


def source(directory):
    archive = {m: original(directory, m) for m in MODULES}
    archive["P.M78890"] = archive["P.M78890"].replace(
        "instance (p q s", "instance instTriangularGaussian (p q s")
    return archive


def gaussian_source(archive, prefix):
    blocks = ["noncomputable section", "namespace " + prefix]
    for m, code in archive.items():
        blocks.append(f"-- Project 11 · {m}\nsection\n{rename(stripped(code), NAMES, m)}\nend")
    return "\n\n".join(blocks + ["end " + prefix, "end\n"])


def ledger(archive):
    for row in source_rows(FILE, archive, NAMES):
        if row["kind"] == "instance":
            row["source_name"] = "w357961.<anonymous:91>"
            row["kind"] = "theorem instance"
        yield row


def comparisons(directory):
    archive = source(directory)
    rows = list(ledger(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check Gaussian combinations ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    proved = "`" + READING + ".LinearSystems.instTriangularGaussian"
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proved)
    return gaussian_source(archive, ISOLATED) + check.replace("EXPECTED_VALUES", "3")


SUITES = {TABLE: comparisons}
