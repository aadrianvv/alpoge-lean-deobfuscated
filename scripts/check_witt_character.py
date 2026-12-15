"""Reconstruct the integral Artin–Hasse coefficients and the finite Witt character."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, TRANSPORT
from check_local_geometry import rename, stripped


TABLE = "abc-witt-character"
FILES = {
    "EulerCongruence": ("P.M81490",),
    "ArtinHasseCoefficients": ("P.M05734",),
    "WittCharacter": ("P.M17840", "P.M61187"),
}
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w846893": "WittCoordinates",
    "w516874": "ArtinHasse", "w961780": "EulerCongruence", "v122109": "one",
    "v227210": "prod", "v074346": "of_map_injective", "w841639": "coeff_eulerDerivative",
    "v633342": "unique_mod", "v036057": "partialSeries", "w926873": "coeff_partialSeries",
    "w394941": "map_partialSeries", "w614867": "partialSeries_succ",
    "w721520": "of_coeff_recurrence", "w558271": "pPowerSum", "w983251": "map_pPowerSum",
    "w174939": "constant_pPowerSum", "w965908": "pPowerSum_congr", "w513829": "hJ",
    "w842588": "pair",
    "w282760": "pPowerCoeff", "w877789": "artinHasseCoeff", "w322027": "artinHasseCoeff_zero",
    "w968936": "pPowerCoeff_zero", "w414123": "pPowerCoeff_one", "w189272": "artinHasseCoeff_one",
    "w407087": "coeff_pPowerSum", "w740678": "artinHasse_recurrence",
    "w108672": "artinHasse_congruence", "w323086": "exponential_congruence",
    "w406116": "factorial_ratio_integral", "w455820": "exponential_eq_one_add",
    "w184917": "artinHasse_pth_power", "w051417": "pth_power_eq_expand_add",
    "w904503": "integral_succ", "w151601": "artinHasseCoeff_integral",
    "w832796": "exists_integral_series", "w428092": "hPartial", "w713276": "hDifferent",
    "w138127": "coordinateProduct", "w135482": "map_coordinateProduct",
    "w660197": "coordinateProduct_eq_comp", "w702358": "ghost_summand_congr",
    "w366698": "ghost_sum", "w527849": "coordinateProduct_congruence",
    "w834916": "constant_coordinateProduct", "w371939": "coordinateProduct_add_congr",
    "w524133": "coordinateProduct_add", "w055743": "hbZero",
    "w360443": "wittCharacter", "w653020": "CharacterCoefficients",
    "w401133": "map_wittCharacter", "w262928": "exists_characterCoefficients",
}


def character_comparisons(directory):
    parts = ["noncomputable section", "namespace " + ISOLATED]
    rows = []
    for title, modules in FILES.items():
        archive = {module: original(directory, module) for module in modules}
        rows.extend(source_rows(f"RationalAbc/LocalEstimate/{title}.lean", archive, NAMES))
        for module, text in archive.items():
            parts.extend(["section", rename(stripped(text), NAMES, module), "end"])
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the Witt character ledger")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "7")])
    return "\n".join(parts)


SUITES = {TABLE: character_comparisons}
