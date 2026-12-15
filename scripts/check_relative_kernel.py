"""Kernel losses for a single coordinate and the full shifted box."""

import re

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_relative import NAMES, LIFT_NAMES, SUPPORT, LIFT_SUPPORT, support


IMAGE_SUPPORT = (
    ("P.M96269", ((11, 16), (43, 43)), "end w322504\nend w357961"),
    ("P.M87874", ((10, 11), (68, 69), (72, 73)), "end w322504\nend w357961"),
)
IMAGE_NAMES = {"v296260": "unitLength", "w481802": "eq_of_le_of_length_ge"}
KERNEL_SUPPORT = (
    ("P.M32817", ((9, 16), (23, 24), (93, 97)), "end w420888\nend w357961.w560388.w779380"),
    ("P.M57609", ((3, 8), (44, 50), (63, 68), (108, 109), (130, 130)), ""),
)
KERNEL_NAMES = {
    "w651474": "mapEnd_gridSpace_le_image", "w767035": "CoordinateKernelEstimate",
    "w026672": "CoordinateKernelInput", "w939290": "BoxKernelInput", "w756988": "BoxMeasureBounds",
    "w181751": "val_inf_sub_le_of_le", "w245241": "mapEnd_smul_le", "w257148": "mapEnd_bot",
    "w275936": "mem_mapEnd_top_iff_fixed", "w457725": "mapEnd_le_iff", "w962122": "mapEnd_sum_le",
}


def kernel_support(directory, names):
    # P.M32817:73–75 are private to RelativeModel. Inline the singleton
    # expansion and the three-line image inequality at their one use.
    text = support(directory, names, KERNEL_SUPPORT)
    before = """  rw [gridSpace_singleton, ← Sub.mapEnd_mul, h i, mul_assoc, ← G.projectGrid_singleton (φ i)]
  exact (G.mapEnd_product_le _ _ ⊤).trans (G.gridSpace_mono fun _ e _ => ⟨i, hi, e.symm⟩)"""
    after = """  rw [gridSpace, G.projectGrid_singleton, ← Sub.mapEnd_mul, h i, mul_assoc, ← G.projectGrid_singleton (φ i)]
  refine le_trans ?_ (G.gridSpace_mono (s := {φ i}) fun _ e _ => ⟨i, hi, e.symm⟩)
  exact (Sub.mapEnd_mul _ _ ⊤).trans_le ((Sub.gc_mapEnd_comapEnd _).monotone_l le_top)"""
    if text.count(before) != 1:
        raise ValueError("Unexpected private projection helpers at P.M32817:96–97")
    return text.replace(before, after)


def image_comparisons(directory, *, kernels=False):
    def source(module):
        return original(directory, module)

    names = validate_model(directory) | NAMES
    root = ROOT / "RationalAbc/LocalEstimate"

    def check(file, expected):
        if not (root / (file + ".lean")).read_text(encoding="utf-8").endswith(expected):
            raise ValueError(f"Check support declarations in {file}")

    check("RelativeModel", support(directory, names, SUPPORT))
    names.update(LIFT_NAMES)
    check("RelativeCells", support(directory, names, LIFT_SUPPORT))
    names.update(IMAGE_NAMES)
    check("RelativeSpace", support(directory, names, IMAGE_SUPPORT))
    if kernels:
        modules = ("P.M28370", "P.M43350")
        names.update(KERNEL_NAMES)
        check("RelativeShifts", kernel_support(directory, names))
        pairs = checked_pairs(source, "abc-relative-kernel.tsv", modules)
        parts = [
            "noncomputable section",
            "open RationalAbcReading.LocalGeometry",
            "open RationalAbcReading.LocalGeometry.PrimeGeometry",
            "open RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates",
        ]
        for module in modules:
            text = rename(stripped(source(module)), names, module)
            parts.extend(["section", text.replace("PrimeGeometry.Estimates", "w439130.w873140"), "end"])
    else:
        # Reopen the ambient namespaces with the original theorem names.
        # In P.M50951 w712659 means subtraction of operators, whereas
        # P.M32817 uses the same spelling for a lemma on grid projections.
        names.pop("w712659")
        pairs = checked_pairs(source, "abc-relative-images.tsv", ("P.M50951",))
        pattern = r"^\(`(w357961(?:\.\w+)+)\.(w\d+), "
        pairs = [re.sub(pattern, lambda m: "(`RationalAbcReading.LocalGeometry."
                        + rename(m[1], names, "") + "." + m[2] + ", ", pair) for pair in pairs]
        parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry",
                 # Expand both products with 1 - e explicitly. The source's
                 # noncomm_ring can leave two scalar actions unmatched here.
                 rename(stripped(source("P.M50951")), names, "P.M50951").replace(
                     "(by noncomm_ring)", "(by rw [mul_sub, sub_mul, mul_one, one_mul])"),
                 "end RationalAbcReading.LocalGeometry"]
    parts.extend(["end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {
    "abc-relative-images": image_comparisons,
    "abc-relative-kernel": lambda directory: image_comparisons(directory, kernels=True),
}
