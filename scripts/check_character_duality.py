"""Compare the duality maps and their common integer character polynomial."""

import csv

from check_abc import ROOT, original
from check_character_lift import lift_names
from check_dual_dimensions import dimension_names
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped

TABLE = "abc-character-duality"
FILES = {
    "ReversedEvaluation": "P.M02900",
    "DualCharacterImage": "P.M93783",
    "WittDuality": "P.M92145",
    "WittLifting": "P.M91836",
}
NAMES = {
    "gen": "evalReversed", "hom": "homogeneousImage",
    "w728889": "evalReversed_X", "w603651": "one_mem_coefficientDegreeSpan",
    "w987655": "pow_mem_coefficientDegreeSpan", "w024724": "evalReversed_monomial_mem",
    "w820937": "monomial_mem_homogeneousImage", "w251655": "one_mem_homogeneousImage",
    "w538118": "mul_mem_homogeneousImage", "w521217": "pow_mem_homogeneousImage",
    "v897839": "GradedImage", "w601455": "gradedImage_one", "w732362": "gradedImage_characterFactor",
    "w375384": "gradedImage_product", "w907001": "character_at_zero",
    "w621345": "character_eq_of_truncation", "w450989": "coeff_frobenius_iterate",
    "w134954": "ev_int_factor", "w592792": "prod_reverseLevel", "w056355": "evalReversed_int",
    "w437572": "constantCoeff_integerCharacterPolynomial", "v681293": "mul_mem_coefficientDegreeSpan",
    "w166669": "support_D", "w797683": "constantCoeff_D", "w160280": "exists_strict_representation",
    "w408990": "derivative_zero_above_cutoff", "w240040": "prime_le_indexWeight",
    "w504471": "image_eq_annihilator", "w312937": "constantTermAfter",
    "w811174": "constantTermAfter_mul", "w247468": "exists_dualityMap",
    "w250137": "hDerivative", "w592256": "hTranslate", "w860469": "hCoeff",
    "w579418": "hLargeDegree", "w728137": "hProduct", "w221587": "hTailZero",
    "w683984": "hImage", "w955033": "exists_dualityData", "w428092": "hImage",
    "v118388": "exists_witt_lifting", "w573381": "hMember",
}


def duality_names(directory):
    return lift_names(directory) | dimension_names(directory) | NAMES


def duality_comparisons(directory):
    names = duality_names(directory)
    rows = []
    root = READING + ".LinearSystems.Coordinates.WittCoordinates"
    parts = ["noncomputable section", "namespace " + ISOLATED, "open " + root,
             "open " + root + ".DualConstruction"]
    for title, module in FILES.items():
        text = original(directory, module)
        if module == "P.M92145":
            names["w592256"] = "hTranslateImage"
        rows.extend(source_rows(f"RationalAbc/LocalEstimate/{title}.lean", {module: text}, names))
        body = rename(stripped(text), names, module)
        if module == "P.M92145":
            # The parent namespace sees both DualConstruction copies.
            # Only use the two lemmas just proved in the isolated replay.
            replay = "_root_." + ISOLATED + ".LinearSystems.Coordinates.WittCoordinates.DualConstruction."
            for lemma in ("exists_dualityMap", "constantCoeff_integerCharacterPolynomial"):
                body = body.replace(lemma, replay + lemma)
        if module == "P.M93783":
            # Pin the coefficient algebra before elaborating the Finsupp zero instance.
            body = body.replace("operatorValue t",
                                "operatorValue (p := p) (K := K) (dep := dep) "
                                "(E := Module.End K (truncatedSpace p dep K N)) t")
        parts.extend(["section", body, "end"])
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the Witt duality ledger")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "4")])
    return "\n".join(parts)


SUITES = {TABLE: duality_comparisons}
