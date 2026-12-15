"""Replay finite approximations, distribution identities and conditional associativity."""

import csv

import check_filtration_identities as identities
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, TRANSPORT

TABLE = "abc-filtration-approximation"
FILE = "RationalAbc/LocalEstimate/FiltrationApproximation.lean"
MODULES = ("P.M26432", "P.M65838", "P.M20347", "P.M95519", "P.M77897")
NAMES = {
    # The same code in P.M49428 names a private proof of the relative bound.
    "w387477": "rel_le_latticeDistance", "w573233": "rel_finset_sup_le",
    "v804745": "BoundedLevels", "w750666": "boundedLevels_truncate",
    "w013470": "exists_same_step_left", "w011977": "integrable_of_level_bounds",
    "w155392": "isFiltration_of_monotone_finite", "w578960": "shiftedRelativeIntegral_le_of_bounded",
    "w192371": "dist_le_of_bounded_rel", "w829514": "dist_truncate_nat_tendsto_zero",
    "w884666": "finite_steps_truncate_discretize", "w020530": "exists_finite_approximation",
    "w299301": "monotone_approximation_on_finset", "w564720": "dense_finite_steps_of_dense",
    "w394851": "step_box_mem_inf_sup_meets", "w372661": "finite_steps_box",
    "w534752": "step_box_mem_of_finite", "w159613": "hMinimalStep",
    "w573381": "hValueAnti", "w080424": "hApprox", "w071384": "hTop",
    "w376180": "hBot", "w433380": "fbot", "w537560": "hMeets",
    "w095602": "integral_grid_steps", "w508773": "boundedLevels_of_finite",
    "w517048": "integrable_comp_step_of_finite", "w115079": "firstMoment_box",
    "w700196": "jointMeasure_Ici_prod_Iio", "w848414": "integral_posPart_sub_eq_integral_rel",
    "w349975": "integral_abs_sub_of_firstMoment_eq", "w542077": "sq_bounds_of_boundedLevels",
    "w307289": "ae_fst_le_snd_of_steps", "w440898": "distribution_eq_of_steps_and_moments",
    "w139756": "step_box_le", "w942824": "distribution_eq_map_add_of_steps_and_moment",
    "w757563": "eq_zero_of_ae_zero_of_left_limit", "w713276": "hNoZero",
    "w801736": "coneInner_indicator_step_add_of_eq",
    "w170518": "centeredPairing", "w633877": "hCentered", "w212942": "integrableSum",
    "w827357": "integrableGap", "w828581": "coneInner_add_le_box",
    "w570824": "inf_le_step_box", "w112386": "eq_of_steps_and_firstMoment_ge",
    "w044329": "box_eq_of_steps_and_firstMoment", "w523642": "box_assoc_of_distrib",
    "w465886": "tendsto_val_step_atTop", "w804951": "isFiltration_of_finite_domination",
    "w083603": "firstMoment_eq_integral_steps", "w446041": "abs_firstMoment_le_of_total_one",
    "w248048": "abs_coneInner_le",
}


def inputs(directory):
    names, blocks = identities.inputs(directory)
    code = identities.named(original(directory, identities.MODULE))
    blocks.append(cone_source({identities.MODULE: code}, names, ISOLATED))
    return names | NAMES, blocks


def comparisons(directory):
    names, blocks = inputs(directory)
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(FILE, archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check filtration approximation ledger")
    blocks.append(cone_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows))))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
