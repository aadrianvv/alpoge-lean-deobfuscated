"""Compare the induced operators and polynomial coefficient laws of P.M79861."""

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped
from check_relative import support
from check_trace_cells import trace_names


TRACE_LENGTH = (
    ("P.M87874", ((7, 21), (28, 44), (66, 69), (74, 76), (91, 93)), ""),
    ("P.M31633", ((10, 13), (50, 52), (71, 74), (86, 86), (111, 113), (134, 134)), ""),
    ("P.M24813", ((9, 13), (128, 129), (178, 183), (195, 198), (201, 203)), ""),
    ("P.M21307", ((9, 17), (27, 28), (70, 70)), "end w357961.w179441"),
    ("P.M53795", ((11, 18), (59, 60), (66, 71), (92, 92)), "end w322504\nend w357961"),
    ("P.M07586", ((7, 14), (25, 27), (92, 92), (170, 170)), ""),
)
LENGTH_NAMES = {
    "w190774": "rel_sup_right", "w399684": "rel_map_map", "w729207": "rel_map_map_of_le",
    "w865360": "rel_eq_map_add_kernel", "w697291": "rel_map_map_of_inf_eq_bot",
    "w101176": "rel_map_map_of_leftInverse", "w462199": "rel_toReal_of_le",
    "w569755": "comap_eq_map_reindex_symm", "w196535": "rel_reindex", "w222933": "rel_up",
    "w118719": "rel_toReal_clip", "w188840": "length_traceTo", "w441530": "traceTo_bot",
    "v834982": "liftFromQuotient", "w754683": "liftFromQuotient_inf", "w965844": "traceTo_inf",
    "w571547": "mapEnd_top_mul_le",
}
EVAL_SUPPORT = (
    ("P.M44118", ((8, 16),), "end w357961.w560388.w846893"),
    ("P.M14023", ((7, 41), (92, 137)), ""),
    ("P.M31764", ((8, 12), (65, 66), (83, 88)), "end Geometry\nend w357961.w560388.w779380"),
    ("P.M33397", ((8, 14), (20, 26)), "end w357961.w560388.w779380"),
)
EVAL_NAMES = {
    "w695311": "ev_X", "w582013": "VectorPolynomials", "v481252": "monomialValue",
    "w161593": "evaluate", "w272823": "evaluate_eq_sum", "w142029": "evaluate_single",
    "w079469": "evaluate_onFinset", "w306969": "map_evaluate", "w244268": "map_evaluate_mem",
    "w188071": "eq_zero_of_forall_eval_zero", "v821012": "map_coeff_eq_zero",
    "v616541": "map_coeff_mem", "w703864": "ext_of_evaluate_eq",
    "w088082": "slotDepth", "w165243": "evaluateAction", "w642609": "zero_of_evaluations_zero",
    "w448273": "coeff_mem_span_range",
}
POLYNOMIAL_NAMES = {
    "w744018": "inducedOperator_smul", "w234962": "inducedOperator_sum", "w190600": "inducedUnit",
    "w785871": "length_trace_unit", "v616541": "coeff_mem_of_values_mem", "w700694": "evaluateAction_sum",
    "w019446": "evaluateAction_induced", "w208539": "coeff_of_block", "w913582": "assemble_blocks",
}


def operator_names(text):
    # Here the qualified name is the polynomial type, and val denotes
    # evaluation of an operator polynomial as in WittLiftData.
    return text.replace("WittCoordinates.boundarySpace", "WittCoordinates.CoordPolynomial").replace(
        "WittCoordinates.val", "WittCoordinates.operatorValue")


def polynomial_names(directory):
    names = trace_names(directory) | LENGTH_NAMES
    root = ROOT / "RationalAbc/LocalEstimate"
    if not (root / "TraceLength.lean").read_text(encoding="utf-8").endswith(support(directory, names, TRACE_LENGTH)):
        raise ValueError("Check the trace length formulas")
    names.update(EVAL_NAMES)
    expected = operator_names(support(directory, names, EVAL_SUPPORT))
    if not (root / "TraceEvaluation.lean").read_text(encoding="utf-8").endswith(expected):
        raise ValueError("Check the polynomial evaluation formulas")
    return names


def polynomial_comparisons(directory):
    module = "P.M79861"

    def source(name):
        return original(directory, name)

    pairs = checked_pairs(source, "abc-trace-polynomials.tsv", (module,))
    names = polynomial_names(directory)
    # Replay every declaration under its own source name, including the
    # first eleven already used in TraceModel. The namespaced v616541 is
    # unrelated to the theorem of the same spelling in P.M14023.
    for component in (*POLYNOMIAL_NAMES, "w401587", "v089970", "w411693", "v834731", "w237600",
                      "w963817", "w228837", "w949909", "w448424", "w746122", "w354963", "w769042"):
        names.pop(component, None)
    pairs = [pair.replace("(`w357961.w560388.w779380.",
                          "(`RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.")
             for pair in pairs]
    text = operator_names(rename(stripped(source(module)), names, module))
    return "\n".join(["noncomputable section", "namespace RationalAbcReading.LocalGeometry", text,
                      "end RationalAbcReading.LocalGeometry", "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {"abc-trace-polynomials": polynomial_comparisons}
