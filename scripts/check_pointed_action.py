"""Compare the coarsening argument and the now-unconditional pointed lift."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_pointed_shifts import SHIFT_NAMES
from check_relative import LIFT_NAMES, NAMES
from check_relative_kernel import KERNEL_NAMES
from check_trace_grid import GRID_NAMES
from check_trace_polynomials import EVAL_NAMES, operator_names
from check_witt_lift_data import NAMES as WITT_NAMES

TABLE = "abc-pointed-action"


def pointed_action_comparisons(directory):
    def source(module):
        return original(directory, module)

    module = "P.M72799"
    pairs = checked_pairs(source, TABLE + ".tsv", (module,))
    names = (validate_model(directory) | NAMES | LIFT_NAMES | KERNEL_NAMES | WITT_NAMES
             | GRID_NAMES | EVAL_NAMES | SHIFT_NAMES)
    names.update({"w714895": "PointedLiftInput", "v118388": "exists_witt_lifting",
                  "Lift": "OperatorLift"})
    # The slot depth and the coordinate depth share a source name.
    text = stripped(source(module)).replace("w846893.w088082", "w846893.coordinateDepth")
    text = text.replace("w731930 val)", "w731930 operatorValue)")
    prefix = "RationalAbcReading.LocalGeometry"
    pairs = [pair.replace("(`w439130.w873140.", "(`" + prefix + ".PrimeGeometry.Estimates.")
             for pair in pairs]
    return "\n".join(["noncomputable section", "namespace " + prefix,
                      operator_names(rename(text, names, module)), "end " + prefix, "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: pointed_action_comparisons}
