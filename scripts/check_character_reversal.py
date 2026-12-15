"""Replay the shifted product, its refactorization and the two error bounds."""

import csv

from check_abc import ROOT, original
from check_character_factorization import factorization_names
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped

TABLE = "abc-character-reversal"
FILES = {"ShiftedCharacter": "P.M14463", "CharacterReversal": "P.M89247"}
NAMES = {
    "w036615": "NilpotentParameters", "w400189": "prime_zero_of_charP",
    "v534788": "pow_eq_zero_of_cut", "w061942": "prefixInverse",
    "w901788": "prefixInverse_mem", "w107263": "cancel_prefix",
    "v642840": "top_character_polynomial", "shift": "scaleDegrees",
    "w140197": "levelPairs", "w420307": "mem_levelPairs", "w532367": "shiftedCharacter",
    "w916649": "mem_scaledDegree", "w226206": "mem_scaledWeight",
    "w061486": "shiftedCharacter_multiplicative", "w594841": "coefficientDegreeSpan_le",
    "w990030": "ev_int_shiftedCharacter", "w058716": "coeff_sub_mem_nonlinear",
    "w681963": "hIndex", "w982945": "hkLevel", "w620892": "ReversedFactors",
    "v983619": "exists_degree_cutoff", "w510091": "exists_reversedFactors",
    "w109480": "parameter_sub_mem", "w592792": "prod_coordinates",
    "v779970": "point_sub_mem", "w974735": "hWeightMono",
}


def reversal_names(directory):
    return factorization_names(directory) | NAMES


def reversal_comparisons(directory):
    names = reversal_names(directory)
    rows = []
    root = READING + ".LinearSystems.Coordinates.WittCoordinates"
    parts = ["noncomputable section", "namespace " + ISOLATED, "open " + root,
             "open " + root + ".WeightSums"]
    for title, module in FILES.items():
        text = original(directory, module)
        rows.extend(source_rows(f"RationalAbc/LocalEstimate/{title}.lean", {module: text}, names))
        parts.extend(["section", rename(stripped(text), names, module), "end"])
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the character reversal ledger")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    parts.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "4")])
    return "\n".join(parts)


SUITES = {TABLE: reversal_comparisons}
