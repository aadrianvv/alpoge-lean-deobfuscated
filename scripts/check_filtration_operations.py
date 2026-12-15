"""Replay sums, changes of variable, closed order and approximation on lattice filtrations."""

import csv

import check_filtration_cone as fc
from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLE = "abc-filtration-operations"
FILE = "RationalAbc/LocalEstimate/FiltrationOperations.lean"
MODULES = ("P.M79233", "P.M72803", "P.M06609", "P.M99878")
NAMES = {
    "w706848": "inf_le_sum_step", "v812981": "sum_le_of_steps", "v539261": "sum_mono",
    "v740152": "sum_const", "w389737": "sum_shift_le", "w795778": "sum_shift",
    "w677939": "step_le_comp_of_le", "w120236": "step_comp_of_iff",
    "w378893": "step_comp_top", "w165091": "step_comp_bot",
    "w543562": "step_comp_inf_le", "w713276": "nonemptyPreimage",
    "w789865": "truncate_eq_comp", "w137357": "discretize_eq_comp",
    "w867610": "ae_le_shift", "w495244": "integrable_snd",
    "w858248": "firstMoment_eq_integral_fst", "w734201": "firstMoment_eq_integral_snd",
    "w192795": "eq_of_le_of_firstMoment_ge", "w727006": "hDistribution",
    "w516820": "firstMoment_sum", "w053346": "distribution_comp",
    "w306626": "integrable_of_linearGrowth", "w641032": "firstMoment_comp",
    "w344297": "sum_comp_sum_comp", "w035470": "sum_comp_comp",
    "w305471": "hClose", "w478441": "approximate_step_of_dense", "w521216": "isClosed_steps_mem",
    "v826455": "isClosed_le_pairs", "w985927": "convFirst", "w515925": "convSecond",
    "w571686": "linearGrowth_clamp", "w081267": "lipschitz_clamp",
    "w429491": "sub_clamp_sq", "w952491": "round_down_error",
    "w734847": "linearGrowth_round_down", "w559687": "dist_comp_comp_sq",
    "w850398": "dist_comp_sq", "w996392": "lipschitz_comp",
    "w743507": "lipschitz_truncate", "w387374": "dist_truncate_sq",
    "w037161": "le_of_integral_sq_bound", "w756577": "dist_discretize_le",
    "w363269": "dist_le_of_le_shift", "w805022": "tendsto_truncate",
    "w626702": "eq_geodesic_of_dist_le", "w225675": "coneNorm",
    "w541394": "box_eq_sumFiltration", "w823686": "step_box",
    "w360990": "coneInner_eq_integral", "w773403": "distribution_box",
    "w927244": "integratedDegree_box_ge", "w357627": "integratedDegree_box_ge_and_mem",
    "w570544": "box_mono", "w693026": "jointMeasure_box_right",
    "w618397": "box_const", "w861523": "box_shift", "w595814": "box_comp_comp",
    "w566749": "box_comp_box_comp", "w141597": "smul_eq_comp",
}


def names_and_inputs(directory):
    names, blocks = fc.names_and_inputs(directory)
    blocks.append(fc.cone_source({m: original(directory, m) for m in fc.MODULES}, names, ISOLATED))
    return names | NAMES, blocks


def source_rows(archive, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = READING + "." + rename(name, names, module)
            loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped filtration operations")


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    names, blocks = names_and_inputs(directory)
    rows = list(source_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the filtration operations ledger")
    blocks.append(fc.cone_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "0"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
