"""Compare the character specializations and Frobenius descent for Witt polynomials."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped, validate_model
from check_trace_polynomials import EVAL_NAMES
from check_witt_character import NAMES as CHARACTER_NAMES

TABLE = "abc-witt-descent"
FILES = {
    "CharacterValues": "P.M39986",
    "FrobeniusDescent": "P.M41683",
    "GradedCoefficients": "P.M99666",
}
NAMES = {
    "w458571": "WeightSums", "w557608": "Factorization",
    "v779542": "truncatedSeries_zero", "w549482": "prime_pow_ne_zero",
    "w568065": "wittCharacter_zero_left", "w234910": "wittCharacter_zero_right",
    "w421609": "wittCharacter_stable", "w100237": "wittCharacter_mul_neg",
    "w609277": "wittCharacter_one_level", "w913582": "wittCharacter_as_aeval",
    "w713358": "aeval_mem_of_powers", "w066430": "aeval_sub_one_mem_of_powers",
    "w336014": "wittCharacter_int_mem", "w693599": "wittCharacter_int_sub_one_mem",
    "w510832": "wittCharacter_int_prime_pow", "w615741": "coeff_iterate_frobenius",
    "w545170": "iterate_frobenius_int",
    "w480998": "ev_congr", "w968919": "map_ev", "v984210": "map_add",
    "w279293": "partial_zero_of_first_derivatives_zero", "w190906": "MultiplicativePolynomial",
    "w322549": "coefficientDegreeSpan", "w445809": "derivative_eigen",
    "v681293": "mul_mem_coefficientDegreeSpan", "v692861": "coeff_frobenius_shift",
    "w802741": "coeff_top_frobenius_zero",
    "v501987": "coeff_frobenius", "w686955": "coeff_frobenius_iterate",
    "w763474": "coeff_iterateFrobenius", "w388720": "iterateFrobenius_add",
    "v650062": "prime_zero_in_algebra", "w588342": "coeff_wittVariables",
    "w360041": "ev_frobenius", "w833319": "taggedVariables",
    "w041320": "expand_taggedVariables", "w263481": "add_of_tagged_identity",
    "w311458": "exists_expand_of_pderiv_zero", "w732893": "multiplicative_of_expand",
    "w713245": "descend_of_linear_coeff_zero", "w961853": "hExponent",
    "v910903": "coord", "w279171": "slotDegree_zero", "w466836": "slotDegree_add",
    "w087714": "slotDegree_nsmul", "w122871": "slotDegree_single",
    "w306171": "slotDegree_single_coord", "w733312": "exists_positive_slotDegree",
    "v463352": "gradedPolynomials", "w646861": "monomial_mem_gradedPolynomials",
    "w621815": "gradedPowers", "w788518": "gradedPowers_gradedMonoid",
    "w549754": "exists_multiple_of_mem_gradedPowers", "w419090": "linearCoeff_mul",
    "w327219": "linearCoeff_prod", "w203552": "multiplicativePolynomials",
    "w383535": "mem_multiplicativePolynomials", "w235538": "coeff_mem_coefficientDegreeSpan",
    "w706110": "graded_coefficientDegreeSpan", "w955768": "linearCoeff_eq_prime_pow",
    "w223392": "linearCoeff_nilpotent",
}


def descent_names(directory):
    return validate_model(directory) | EVAL_NAMES | CHARACTER_NAMES | NAMES


def named_instance(text):
    before = "instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid"
    if text.count(before) != 1:
        raise ValueError("Check the anonymous graded monoid instance in P.M99666")
    return text.replace(before, before.replace("instance ", "instance instGradedPowers "))


def descent_rows(archive, names):
    for title, module in FILES.items():
        for row in source_rows(f"RationalAbc/LocalEstimate/{title}.lean",
                               {module: archive[module]}, names):
            if row["kind"] == "instance":
                row["kind"] = "theorem instance"
                row["source_name"] = row["source_name"].rsplit(".", 1)[0] + (
                    f'.<anonymous:{row["source_line"]}>')
            yield row


def descent_comparisons(directory):
    names = descent_names(directory)
    archive = {m: original(directory, m) for m in FILES.values()}
    archive["P.M99666"] = named_instance(archive["P.M99666"])
    rows = list(descent_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the Frobenius descent ledger")
    parts = ["noncomputable section", "namespace " + ISOLATED,
             "open " + READING + ".LinearSystems.Coordinates.WittCoordinates"]
    for module, text in archive.items():
        names["w573381"] = "hNotDvd" if module == "P.M41683" else "hNonzero"
        parts.extend(["section", rename(stripped(text), names, module), "end"])
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    proved = ", ".join("`" + row["reading_name"] for row in rows if row["kind"] == "theorem instance")
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proved)
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "5")])
    return "\n".join(parts)


SUITES = {TABLE: descent_comparisons}
