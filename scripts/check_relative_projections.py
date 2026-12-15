"""A standalone construction of coefficient projections on the measured grid."""

import re

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_local_lifts import PROJECTION_MODULES, projection_source
from check_relative import NAMES, support


# The first two groups of helper lemmas from P.M32817 are private to
# RelativeModel. Replay their exact source with the finite-union argument.
PROJECTION_SUPPORT = (
    ("P.M32817", ((9, 16), (23, 24), (30, 31), (57, 72), (98, 124)),
     "end w357961.w560388.w779380"),
)
PROJECTION_NAMES = {
    "w605820": "stable_kernel_of_shift", "w449729": "inf_gridSpace_union",
    "w724123": "length_inf_gridSpace_union", "w475361": "length_inf_gridSpace_biUnion",
    "w821279": "hDisjoint",
}


def projection_comparisons(directory):
    def source(module):
        return original(directory, module)

    names = validate_model(directory) | NAMES
    root = ROOT / "RationalAbc/LocalEstimate"
    if not (root / "RelativeModel.lean").read_text(encoding="utf-8").endswith(support(directory, names)):
        raise ValueError("Check the support declarations for the relative bounds")
    names.update(PROJECTION_NAMES)
    expected = support(directory, names, PROJECTION_SUPPORT)
    if not (root / "RelativeStable.lean").read_text(encoding="utf-8").endswith(expected):
        raise ValueError("Check the grid-stability lemmas")

    pairs = checked_pairs(source, "abc-relative-projections.tsv", PROJECTION_MODULES)
    pairs = [pair.replace("(`w439130.w873140.", "(`RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates.")
             for pair in pairs]
    parts = [
        "noncomputable section", "namespace RationalAbcReading.LocalGeometry",
        "attribute [local instance 2000] AddGroup.toSubNegMonoid AddCommGroup.toAddGroup "
        "NonUnitalNonAssocRing.toAddCommGroup",
        "set_option maxHeartbeats 1200000",
    ]
    # Preserve the theorem component v121055 (subtraction in P.M10111).
    # Only the projection field has that spelling in the ambient model.
    names.pop("v121055")
    for module in PROJECTION_MODULES:
        text = stripped(projection_source(module, source(module)))
        text = text.replace("G.v121055", "G.gridSpace").replace("w420888.v121055", "w420888.gridSpace")
        parts.extend(["section", rename(text, names, module), "end"])
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-relative-projections": projection_comparisons}
