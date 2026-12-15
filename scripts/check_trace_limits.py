"""Check the finite product and graph limit arguments over the shared lattice."""

from check_abc import CHECK_PAIRS, checked_pairs, declarations, original
from check_local_geometry import rename, stripped, validate_model
from check_relative import NAMES, LIFT_NAMES
from check_relative_kernel import IMAGE_NAMES
from check_valued_subspaces import NAMES as VALUED_NAMES


def limit_comparisons(directory):
    def source(module):
        return original(directory, module)

    modules = ("P.M29268", "P.M07586")
    pairs = checked_pairs(source, "abc-trace-limits.tsv", modules)
    names = validate_model(directory) | VALUED_NAMES | NAMES | LIFT_NAMES | IMAGE_NAMES
    names["w179441"] = "Subquotients"
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in modules:
        local = names.copy()
        for _, name in declarations(module, source(module)).values():
            local.pop(name.rsplit(".", 1)[-1], None)
        # The graph proof calls the lattice limit theorem of the same source spelling.
        body = stripped(source(module)).replace("w919496.w645728", "w919496.exists_limit_of_cauchy")
        parts.extend(["section", rename(body, local, module), "end"])
    pairs = [pair.replace("(`w357961.w179441.", "(`RationalAbcReading.LocalGeometry.LinearSystems.Subquotients.")
             .replace("(`w357961.w904066.", "(`RationalAbcReading.LocalGeometry.LinearSystems.Endomorphisms.")
             for pair in pairs]
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-trace-limits": limit_comparisons}
