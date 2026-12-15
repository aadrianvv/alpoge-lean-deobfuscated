"""Vector-valued Witt translation and the degree cutoff for a cell action."""

from check_abc import CHECK_PAIRS, checked_pairs, declarations, original
from check_trace_grid import grid_names
from check_trace_polynomials import EVAL_NAMES, operator_names
from check_local_geometry import rename, stripped


CALCULUS_NAMES = {
    "w558381": "ev_zero", "w258541": "D_eq_coeff", "v393700": "ev_add",
    "w166669": "support_D",
}
TRANSLATION_NAMES = {
    "w211143": "evaluate_zero", "w942729": "scaleVector", "w106358": "scaleVector_apply",
    "w958678": "evaluate_scaleVector", "w921992": "shift_apply", "w451283": "evaluate_shift",
    "w466836": "slotDegree_add", "w210915": "shift_degree",
    "v345744": "translatedAction", "w763711": "evaluate_translatedAction",
    "w725316": "translatedAction_eq_zero", "w106233": "translatedAction_degree",
    "w363392": "commute_grid_projection", "w529102": "sum_blocks",
    "w455461": "eq_zero_of_blocks", "w513512": "exists_intermediate_block",
    "v036057": "multiplyBoth", "w890355": "multiplyBoth_apply", "w539617": "inverse_block_le",
    "w290419": "Blocks", "w713276": "hBlock",
}
ADDITIVE_INSTANCES = (
    "attribute [local instance 2000] AddCommGroup.toAddCommMonoid AddCommMonoid.toAddMonoid "
    "AddMonoid.toAddZeroClass AddZeroClass.toZero"
)


def translation_names(directory):
    # v616541 here is the statement about coefficients of a vector polynomial,
    # distinct from the spelling in the induced-operator argument.
    return grid_names(directory) | EVAL_NAMES | CALCULUS_NAMES | TRANSLATION_NAMES


def translation_comparisons(directory):
    def source(module):
        return original(directory, module)

    vector, action = "P.M14023", "P.M13501"
    modules = (vector, action)
    pairs = checked_pairs(source, "abc-vector-translations.tsv", modules)
    names = translation_names(directory)
    for module in modules:
        for _, name in declarations(module, source(module)).values():
            names.pop(name.rsplit(".", 1)[-1], None)
    names["shift"] = "sourceShift"
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry"]
    for module in modules:
        parts.append("section")
        if module == action:
            parts.append(ADDITIVE_INSTANCES)
        parts.extend([operator_names(rename(stripped(source(module)), names, module)), "end"])
    pairs = [pair.replace("(`w357961.w560388.w779380.w582013.",
                          "(`RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.VectorPolynomials.")
             .replace(".shift, `", ".sourceShift, `") for pair in pairs]
    parts.extend(["end RationalAbcReading.LocalGeometry", "end",
                  CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {"abc-vector-translations": translation_comparisons}
