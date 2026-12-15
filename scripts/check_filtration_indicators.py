"""Compare the filtration proofs after rebuilding the same archived objects in isolation."""

import csv
from functools import partial

import check_filtration_operations as ops
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLES = {
    "abc-filtration-indicators": ("FiltrationIndicators", ("P.M71103", "P.M03773", "P.M81167")),
}
NAMES = {
    "w773476": "jointMeasure_translate", "w873038": "measurable_if_le_fst",
    "w648317": "jointMeasure_indicator_step", "w074202": "integrable_fst_mul_snd",
    "w129695": "coneInner_translate_left", "w744319": "coneInner_translate_right",
    "w787464": "zero_translate_eq_const", "w120078": "coneInner_const",
    "w669734": "firstMoment_translate", "w745794": "firstMoment_zero",
    "w727818": "firstMoment_const", "w064075": "firstMoment_smul",
    "w315221": "coneInner_indicator_step", "w470132": "step_indicator_one",
    "w011712": "coneInner_indicator_step_indicator_step",
    "w229852": "coneInner_indicator_indicator", "w226703": "indicator_top",
    "w390320": "indicator_bot", "w489059": "firstMoment_indicator",
    "w626534": "coneNorm_indicator_sq", "w748461": "coneNorm_sq_eq_integral",
    "w311355": "distribution_mapPreserving", "w274516": "firstMoment_mapPreserving",
    "w269363": "dist_mapPreserving", "w600814": "dist_translate",
    "w323513": "ae_mem_Icc_of_steps", "w757145": "coneNorm_sq_le_of_steps",
    "w350915": "integrable_on_interval_prod_joint", "w864124": "intervalIntegrable_indicator_step",
    "w727992": "coneInner_eq_intervalIntegral_of_steps",
    "w044525": "coneInner_comm", "w206583": "coneInner_self",
    "w087532": "coneInner_zero_right", "w468558": "coneInner_zero_left",
    "w659468": "coneInner_smul_right", "w491093": "continuous_coneInner",
    "v758105": "dist_sq_eq", "w366186": "abs_coneInner_sub_le",
    "w047084": "IndicatorProof", "w374974": "integrable_signedStep",
    "w277475": "integrable_signedStep_mul_snd",
    "w371685": "centered_coneInner_step_eq_integral",
    "w447700": "coneInner_eq_integral_steps", "w164374": "integrable_centered_inf_step",
    "w881173": "coneInner_indicator_eq_integral", "w403311": "dist_indicator_sq",
    "w945007": "tendsto_val_step_left", "w646039": "tendsto_indicator_step_left",
    "w937969": "tendsto_coneInner_indicator_step_left", "w351559": "tendsto_val_inf_step_left",
    "w432727": "le_of_ae_le_of_left_limits", "w304750": "eq_of_ae_eq_of_left_limits",
    "w852331": "ae_eq_of_ae_le_of_integral_ge",
    "w581256": "integratedDegree_eq_integral", "w259590": "coneInner_indicator_top",
    "w911232": "coneInner_eq_integratedDegree",
    "w057316": "coneInner_indicator_supermodular", "w601784": "dist_indicator",
    "w335166": "abs_coneInner_indicator_sub_le", "w008836": "centered_inf_step_mono",
    "w068042": "coneInner_indicator_mono", "w881159": "step_zero_greatest_maximizer",
    "w383440": "step_greatest_maximizer", "w359561": "integral_excess_le_box",
    "w212942": "integrableExcess", "w827357": "integrableCorrection",
    "w724603": "integrableBoxExcess",
}


def source_rows(file, archive, names):
    text = (ROOT / file).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(file, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = READING + "." + rename(name, names, module)
            loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=file,
                       reading_line=loc)
    if targets:
        raise ValueError(f"Unmapped declarations in {file}")


def inputs(directory):
    names, blocks = ops.names_and_inputs(directory)
    archive = {m: original(directory, m) for m in ops.MODULES}
    blocks.append(cone_source(archive, names, ISOLATED))
    # Some private helpers in earlier groups use the same codes in other namespaces.
    return names | NAMES, blocks


def comparisons(table, directory):
    names, blocks = inputs(directory)
    for key, (title, modules) in TABLES.items():
        archive = {m: original(directory, m) for m in modules}
        blocks.append(cone_source(archive, names, ISOLATED))
        if key == table:
            break
    else:
        raise ValueError(f"Unknown suite {table}")
    rows = list(source_rows(f"RationalAbc/LocalEstimate/{title}.lean", archive, names))
    with (ROOT / f"data/{table}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError(f"Check ledger {table}")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(values)))
    return "\n".join(blocks)


SUITES = {table: partial(comparisons, table) for table in TABLES}
