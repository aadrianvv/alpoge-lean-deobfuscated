"""Compare two support modules for the L² model on the checked metric cone interface."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-moments-embedding"
FILES = {
    "P.M46146": "RationalAbc/LocalEstimate/MomentBounds.lean",
    "P.M28515": "RationalAbc/LocalEstimate/ConeEmbedding.lean",
}
NAMES = {
    "w357961": "LinearSystems", "w496227": "ExcessIntegrals",
    "w691844": "positivePart_le_exp_two_mul", "w445516": "integrable_exp_of_excess_le",
    "w189907": "hStripBound", "w298863": "integrable_abs_pow_of_excess_le",
    "w972188": "HasAllMoments", "w766448": "measurable", "v425929": "integrable",
    "v121055": "sub", "v078602": "sum", "w523584": "even_pow_tangent_le",
    "w107538": "hDerivative", "w927401": "odd_pow_increment_bound",
    "w641148": "hMaxPow", "w881442": "hMax", "w221497": "hMomentMono",
    "w243281": "hMixedZero", "w916028": "integral_mul_odd_pow_add_le",
    "w341382": "even_moment_sum_le", "w247268": "exists_measure_of_dominated_additive",
    "w903466": "MetricCone", "v767560": "HadamardSpace",
    "w345123": "map_add_inner_smul", "w573381": "hv",
    "w530770": "coneInner", "w225675": "coneNorm", "w909958": "coneNorm_box_sq",
    "w966426": "eq_box_of_coneNorm_le_of_coneInner", "w603083": "coneNorm_nonneg",
    "v758105": "dist_sq_eq", "w889675": "coneNorm_smul", "w659468": "coneInner_smul_right",
}


def translated(module, code):
    if module == "P.M28515":
        # Distinguish the local namespace from the existing MetricCone class.
        code = code.replace("namespace w903466", "namespace ConeEmbedding")
        code = code.replace("end w903466", "end ConeEmbedding")
        code = code.replace("w357961.w903466.", "w357961.ConeEmbedding.")
    return rename(code, NAMES, module)


def source_block(module, code, prefix):
    opened = "\nopen RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone" if module == "P.M28515" else ""
    return (f"noncomputable section\nnamespace {prefix}{opened}\n\n-- Project 11 · {module}\n"
            f"{translated(module, stripped(code))}\n\nend {prefix}\nend\n")


def source_rows(module, code):
    file = FILES[module]
    text = (ROOT / file).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(file, text).items()}
    for line, (kind, name) in index(module, code).items():
        target = READING + "." + translated(module, name)
        loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=module, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError(f"Unmapped declarations in {file}")


def comparisons(directory):
    archive = {m: original(directory, m) for m in FILES}
    rows = [r for m, code in archive.items() for r in source_rows(m, code)]
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the moment and embedding ledger")
    blocks = [source_block(m, code, ISOLATED) for m, code in archive.items()]
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "0"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
