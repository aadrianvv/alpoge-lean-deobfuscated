"""Check support calculus and strictly increasing moments at fixed slot weights."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped, validate_model
from check_relative_duality import DUAL_NAMES
from check_witt_lift_data import NAMES as LIFT_NAMES

TABLE = "abc-weight-supports"
MODULES = ("P.M67256", "P.M59360")
NAMES = {
    "w889322": "DegreeSpaces", "w038336": "AdditiveRelation",
    "w691656": "additive_eq", "v663963": "comap", "v459462": "prod_mem",
    "v027533": "pow_mem", "w510676": "natCast_mul_mem", "w143685": "prod_mem_univ",
    "w901464": "pow_mem_univ", "w035970": "prod_sub_one_mem", "w049549": "prod_sub_prod_mem",
    "w244032": "pow_sub_pow_mem", "v897839": "Supports", "w601455": "supports_one",
    "v227210": "prod", "w098789": "coeff_mul_sub_mem", "w259142": "coeff_prod_sub_mem",
    "w713276": "hDistinct", "w918091": "hConstRight",
    "v544855": "prime_pos", "w459553": "one_lt_prime", "w439098": "levelMoment_add",
    "w740835": "indicatorWeight_singleton", "w014659": "indicatorWeight_nonneg",
    "w402336": "unitWeight_le_of_mem", "w145762": "HasWeights", "w875984": "NonlinearWeights",
    "w877300": "additive_hasWeights", "w342775": "degree_pos", "w007495": "nonlinear_of_add",
    "w273482": "hasWeights_single", "w449706": "MomentLE", "w657223": "MomentLT",
    "w941058": "additive_momentLE", "w372362": "momentLT_add_momentLE",
    "w890937": "momentLT_single", "w795580": "hWeights", "w337813": "hSupport",
    "v660036": "prime_le_shiftedWeight", "w824084": "prime_geometric_sum_le",
}


def weight_names(directory):
    return validate_model(directory) | LIFT_NAMES | DUAL_NAMES | NAMES


def weight_rows(archive, names):
    targets = {}
    for title in ("WeightSupports", "RelativeDuality"):
        path = f"RationalAbc/LocalEstimate/{title}.lean"
        for loc, item in index(path, (ROOT / path).read_text(encoding="utf-8")).items():
            if title == "WeightSupports" or ".WeightSums." in item[1]:
                if item in targets:
                    raise ValueError(f"Repeated reading of {item}")
                targets[item] = path, loc
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = READING + "." + rename(name, names, module)
            path, loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=path,
                       reading_line=loc)
    if targets:
        raise ValueError(f"Unpaired weight declarations {targets}")


def weight_comparisons(directory):
    archive = {module: original(directory, module) for module in MODULES}
    names = weight_names(directory)
    rows = list(weight_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the weight support ledger")
    parts = ["noncomputable section", "namespace " + ISOLATED,
             "open " + READING + ".LinearSystems.Coordinates.WittCoordinates"]
    for module, text in archive.items():
        parts.extend(["section", rename(stripped(text), names, module), "end"])
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "6")])
    return "\n".join(parts)


SUITES = {TABLE: weight_comparisons}
