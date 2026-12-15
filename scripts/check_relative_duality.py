"""Monomial shifts and low-weight vanishing in the common geometry model."""

import re

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_relative import NAMES, support


DUAL_SUPPORT = (
    ("P.M59360", ((7, 10), (16, 22), (27, 30)), "end w357961.w560388.w846893.w458571"),
    ("P.M57609", ((3, 8), (110, 110), (130, 130)), ""),
)
DUAL_NAMES = {
    "w458571": "WeightSums", "w344183": "real_weight_eq_sum", "w180756": "dualWeight_add",
    "w451943": "dualWeight_single", "w371672": "LowWeightInput",
}


def duality_comparisons(directory):
    def source(module):
        return original(directory, module)

    names = validate_model(directory) | NAMES
    root = ROOT / "RationalAbc/LocalEstimate"
    if not (root / "RelativeModel.lean").read_text(encoding="utf-8").endswith(support(directory, names)):
        raise ValueError("Check the support declarations for the relative bounds")
    names.update(DUAL_NAMES)
    expected = support(directory, names, DUAL_SUPPORT)
    if not (root / "RelativeDuality.lean").read_text(encoding="utf-8").endswith(expected):
        raise ValueError("Check the weight identities and low-weight premise")

    modules = ("P.M76083", "P.M79791")
    pairs = checked_pairs(source, "abc-relative-duality.tsv", modules)
    # Methods on GradedWittAction must be declared in that namespace for
    # dot notation. Keep every archived declaration's own final component.
    pattern = r"^\(`(w439130(?:\.\w+)+)\.(w\d+), "
    pairs = [re.sub(pattern, lambda m: "(`RationalAbcReading.LocalGeometry."
                    + rename(m[1], names, "") + "." + m[2] + ", ", pair) for pair in pairs]
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in modules:
        parts.extend(["section", rename(stripped(source(module)), names, module), "end"])
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-relative-duality": duality_comparisons}
