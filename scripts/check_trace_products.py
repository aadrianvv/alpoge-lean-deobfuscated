"""Compare both product arguments, including their earlier supporting lemmas."""

from check_abc import CHECK_PAIRS, checked_pairs, declarations, original
from check_local_geometry import rename, stripped, validate_model
from check_valued_subspaces import NAMES as VALUED_NAMES


def product_comparisons(directory):
    def source(module):
        return original(directory, module)

    modules = ("P.M87874", "P.M31633")
    pairs = checked_pairs(source, "abc-trace-products.tsv", modules)
    names = validate_model(directory) | VALUED_NAMES | {"w179441": "Subquotients"}
    # Keep references between the two source files intact. The one plain
    # name, up, already exists in the same namespace in the reading.
    for module in modules:
        for _, name in declarations(module, source(module)).values():
            names.pop(name.rsplit(".", 1)[-1], None)
    names["up"] = "sourceUp"
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in modules:
        parts.extend(["section", rename(stripped(source(module)), names, module), "end"])
    pairs = [pair.replace("(`w357961.w924590.", "(`RationalAbcReading.LocalGeometry.LinearSystems.MeasuredSystem.")
             .replace("(`w357961.w322504.", "(`RationalAbcReading.LocalGeometry.LinearSystems.ValuedSpace.")
             .replace("(`w357961.w179441.", "(`RationalAbcReading.LocalGeometry.LinearSystems.Subquotients.")
             .replace(".up, `", ".sourceUp, `") for pair in pairs]
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-trace-products": product_comparisons}
