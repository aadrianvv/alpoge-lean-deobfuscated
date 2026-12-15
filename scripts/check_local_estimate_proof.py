"""Replay all 24 applications in the archived local-estimate theorem."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped

TABLE = "abc-local-estimate-proof"
INPUTS = {
    "w514697": "threshold_extension", "w298438": "uniformFiniteGridLift",
    "w150068": "traceOfCellSets", "w825460": "assembleApproximateLifts",
    "w662427": "pointedLift", "w227058": "monomial_shift_and_units",
    "w295783": "constructCoefficientProjections", "w923424": "liftLengthBounds",
    "w843778": "scale_input", "w837317": "LocalEstimate.slab_measure_bound",
    "w281775": "box_reduction", "w006023": "liftWeightBounds",
    "w951539": "liftThresholdBounds", "w203591": "liftWordBounds",
    "w250036": "coordinateKernelBound", "w824233": "boxKernelLowerBound",
    "w133101": "low_weight_projection_vanishes", "w221840": "translated_span_input",
    "w468892": "upperRelativeBound", "w309904": "lowerRelativeBound",
    "w965133": "division_input", "w119621": "transfer_input", "w143408": "height_input",
    "w081014": "combineLocalBounds",
}
NAMES = INPUTS | {
    "w439130": "PrimeGeometry", "w873140": "Estimates", "w779380": "LocalEstimateAt",
    "w885786": "auxiliaryHeight", "w810608": "assembleLocalEstimate",
}


def proof_comparisons(directory):
    def source(module):
        return original(directory, module)

    module = "P.M02305"
    pairs = checked_pairs(source, TABLE + ".tsv", (module,))
    prefix = "RationalAbcReading.LocalGeometry"
    pairs = [pair.replace("(`w439130.w873140.", "(`" + prefix + ".PrimeGeometry.Estimates.")
             for pair in pairs]
    return "\n".join(["namespace " + prefix, rename(stripped(source(module)), NAMES, module),
                      "end " + prefix, CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: proof_comparisons}
