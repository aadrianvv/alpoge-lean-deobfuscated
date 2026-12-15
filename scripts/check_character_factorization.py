"""Compare character factorization and the coefficient calculation for a product."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped
from check_weight_supports import weight_names
from check_witt_descent import descent_names

TABLE = "abc-character-factorization"
FILES = {"CharacterFactorization": "P.M17682", "CharacterProduct": "P.M39887"}
NAMES = {
    "v236714": "characterFactor", "w621345": "character_congr",
    "w031410": "series_at_zero", "w607681": "character_eq_one_of_zero_arguments",
    "w627168": "character_pow_eq_one", "w503742": "coeff_variable_at",
    "w565426": "ev_characterFactor", "w255917": "characterFactor_expansion",
    "w600279": "characterFactor_graded", "w215981": "characterFactor_pow_eq_one",
    "w060886": "expand_characterFactor", "w888851": "linearCoeff_characterFactor",
    "w103947": "characterFactor_multiplicative", "w922275": "coeff_characterFactor_shape",
    "w056559": "factor_step", "w211147": "exists_factorization",
    "w888348": "integerCharacterPolynomial", "w323136": "ev_variables", "w558381": "ev_zero",
    "w045409": "hLinear", "w417284": "hConstant", "w569163": "hResidual",
    "w745081": "hLinearCoeff", "w366876": "frontParameter", "w043800": "hTailNil",
    "v958399": "coordAt", "w330876": "multiplicative_prod",
    "w129107": "coeff_iterateFrobenius_variables", "w340274": "map_characterFactor",
    "w299789": "ev_int_characterFactor", "w679714": "coeff_single_via_aeval",
    "w451731": "coeff_characterFactor_at_power", "w713386": "slotDegree_level_zero",
    "w493572": "slotDegree_ne_zero", "w015320": "additive_slotDegree",
    "w732362": "supports_characterFactor", "w857549": "coeff_characterFactor_sub_mem",
    "w595270": "coeff_product_sub_mem",
}


def factorization_names(directory):
    return descent_names(directory) | weight_names(directory) | NAMES


def factorization_comparisons(directory):
    names = factorization_names(directory)
    rows = []
    root = READING + ".LinearSystems.Coordinates.WittCoordinates"
    parts = ["noncomputable section", "namespace " + ISOLATED, "open " + root,
             "open " + root + ".WeightSums"]
    for title, module in FILES.items():
        text = original(directory, module)
        rows.extend(source_rows(f"RationalAbc/LocalEstimate/{title}.lean", {module: text}, names))
        # In isolation these two theorems live outside the namespace
        # of the imported predicate. Supply their receivers explicitly.
        if module == "P.M17682":
            text = text.replace("w569163.w713245 hp w745081", "w190906.w713245 hp w569163 w745081")
            text = text.replace("h.w056559 hc K hp", "w190906.w056559 hc K hp h")
        parts.extend(["section", rename(stripped(text), names, module), "end"])
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the character factorization ledger")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "3")])
    return "\n".join(parts)


SUITES = {TABLE: factorization_comparisons}
