"""Relative length bounds in the same measured model as the geometric lifts."""

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model


# Only these excerpts supplement the geometry and lattice declarations.
# A single monotonicity lemma appears with two source qualifications.
SUPPORT = (
    ("P.M18542", ((11, 20),), "end v747052\nend w357961"),
    ("P.M07586", ((7, 17),), "end Elements\nend w357961.w904066"),
    ("P.M32817", ((9, 16), (23, 24), (29, 92)), "end w420888\nend w357961.w560388.w779380"),
    ("P.M19143", ((7, 18),), "end w357961.w560388.w779380.w403251"),
    ("P.M41727", ((11, 11), (18, 21), (26, 30), (35, 35)), "end w689164\nend w357961.w560388"),
    ("P.M31216", ((10, 15), (63, 63), (114, 122)), "end w439130.w873140"),
    ("P.M67108", ((18, 18), (26, 28)), "end w439130.w873140"),
    ("P.M57609", ((3, 8), (27, 32), (69, 90), (111, 114), (130, 130)), ""),
)

NAMES = {
    "w316784": "mapEnd_mono", "w904066": "Endomorphisms", "w403251": "DualWeights",
    "w748904": "dualWeight_one", "v011456": "substitute", "v350108": "joinList",
    "w213154": "thresholdJoin", "w451021": "polynomialConstraint", "w124723": "relaxAtom",
    "w005883": "projectGrid_eq_sum", "w936783": "projectGrid_mul_component",
    "w861796": "projectGrid_singleton", "w051792": "projectGrid_mul", "w482045": "projectGrid_univ",
    "w513361": "projectGrid_union", "w413679": "projectGrid_apply_twice",
    "v609111": "mem_gridSpace_iff", "w958106": "mapEnd_projectGrid_le",
    "v448120": "gridSpace_singleton", "w992666": "mapEnd_product_le",
    "w020777": "gridSpace_mono", "w566913": "gridSpace_univ", "v538152": "gridSpace_empty",
    "v838377": "gridSpace_inter", "v796781": "gridSpace_le", "w712659": "mapEnd_gridSpace_le",
    "w556306": "ShiftAndUnits", "w239211": "ProjectionInput", "w598519": "BoxKernelEstimate",
    "w745747": "LowWeightVanishing", "w823176": "TranslatedSpanInput",
    "v549297": "RelativeUpperBound", "v741303": "RelativeLowerBound",
    "w609971": "UpperBoundInput", "w437526": "LowerBoundInput",
    "v834982": "coordinatesOverSlots", "v394629": "boxParameters",
}


def support(directory, names, support_modules=SUPPORT):
    blocks = [
        "noncomputable section",
        "namespace RationalAbcReading.LocalGeometry",
        "open LinearSystems.Coordinates.GaussianGrid LinearSystems.Coordinates.WittCoordinates",
        "open LinearSystems.Coordinates (LatticeExpression)",
    ]
    for module, ranges, close in support_modules:
        text = stripped(original(directory, module, *ranges))
        if close:
            text += "\n" + close
        span = ", ".join(str(a) if a == b else f"{a}–{b}" for a, b in ranges)
        blocks.append(f"-- Project 11 · {module} · lines {span}\nsection\n{rename(text, names, module)}\nend")
    blocks.append("end RationalAbcReading.LocalGeometry\n")
    return "\n\n".join(blocks)


LIFT_SUPPORT = (
    ("P.M59107", ((8, 46),), "end w478944\nend w357961.w560388.w779380"),
    ("P.M92652", ((8, 12), (35, 38), (153, 154)), "end w357961.w560388.w779380.w602720"),
    ("P.M89801", ((7, 44), (65, 67), (123, 125)), ""),
    ("P.M87874", ((8, 11), (68, 71)), "end w322504\nend w357961"),
    ("P.M07586", ((7, 14), (54, 57), (92, 95), (103, 105)), "end w674033\nend w357961.w904066"),
    ("P.M57609", ((3, 8), (42, 43), (105, 106), (130, 130)), ""),
)

LIFT_NAMES = {
    "w261979": "measurable_weightedSum", "w110173": "measurable_pairSum",
    "w558465": "measurableSet_forall", "w839738": "measurable_pairSum_apply",
    "w352401": "measurable_outerRegion", "w190127": "measurable_outerTail",
    "w450023": "measurable_uncutStrip", "w041753": "measurable_truncatedStrip",
    "w880542": "measurable_y", "w945650": "sum_indicator", "w336172": "measurable_halfspace",
    "w602720": "GaussianCells", "w847327": "FixedCell", "v003453": "inter", "v005054": "union",
    "v189769": "iInter", "v021713": "iUnion", "w079728": "Samples",
    "w888395": "weightedSum_single_both", "w525428": "weightedSum_single_second",
    "w827200": "weightedSum_second", "w949993": "weightedSum_first", "w570403": "cell_length",
    "w847496": "length_nonneg", "w168669": "length_mono", "w674033": "Lengths",
    "w587067": "inf_comap_bot_of_injective", "w345205": "length_mapEnd_of_injective",
    "w735663": "SlabBound", "w682442": "WeightBoundInput", "w976117": "ThresholdBoundInput",
}


def relative_comparisons(directory, *, lifts=False):
    def source(module):
        return original(directory, module)

    names = validate_model(directory) | NAMES
    path = ROOT / "RationalAbc/LocalEstimate/RelativeModel.lean"
    if not path.read_text(encoding="utf-8").endswith(support(directory, names)):
        raise ValueError("The relative bound dependencies differ from the archived passages")
    modules = ("P.M68730", "P.M76110")
    table = "abc-relative.tsv"
    if lifts:
        modules = ("P.M83101", "P.M16142")
        table = "abc-relative-lifts.tsv"
        names.update(LIFT_NAMES)
        # In both lift proofs v129527 occurs only as a GaussianModel projection.
        names["v129527"] = "boundarySpace"
        path = ROOT / "RationalAbc/LocalEstimate/RelativeCells.lean"
        if not path.read_text(encoding="utf-8").endswith(support(directory, names, LIFT_SUPPORT)):
            raise ValueError("The cell geometry dependencies differ from the archived passages")
    pairs = checked_pairs(source, table, modules)
    parts = [
        "noncomputable section",
        "open RationalAbcReading.LocalGeometry",
        "open RationalAbcReading.LocalGeometry.PrimeGeometry",
        "open RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates",
    ]
    for module in modules:
        text = rename(stripped(source(module)), names, module)
        parts.extend(["section", text.replace("PrimeGeometry.Estimates", "w439130.w873140"), "end"])
    parts.extend(["end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {
    "abc-relative": relative_comparisons,
    "abc-relative-lifts": lambda directory: relative_comparisons(directory, lifts=True),
}
