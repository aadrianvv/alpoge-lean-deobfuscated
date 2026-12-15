"""Re-elaborate the full bounded coefficient construction of P.M33397."""

import csv
import re

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped, validate_model
from check_trace_grid import GRID_NAMES
from check_trace_polynomials import EVAL_NAMES
from check_vector_translations import ADDITIVE_INSTANCES, TRANSLATION_NAMES

TABLE = "abc-grid-coefficients"
MODULE = "P.M33397"
FILE = "RationalAbc/LocalEstimate/GridCoefficients.lean"
EVALUATION = "RationalAbc/LocalEstimate/TraceEvaluation.lean"
NAMES = {
    "w720778": "DegreeBox", "w440747": "RationalAbcReading.LocalEstimate.finite_degree_box",
    "w353206": "evaluateBox", "w075074": "evaluate_extendByZero",
    "w857233": "extendByZero_inside", "w348123": "extendByZero_outside",
    "w551226": "eq_zero_of_evaluateBox", "v201174": "coefficientProjection",
    "v089376": "CoefficientModel", "w006465": "invariant_coefficients",
    "w582376": "invariant_grid", "w941090": "diagonal_action",
    "w268723": "coefficientProjection_apply", "v644959": "actOnTuple",
    "v918804": "translationMatrix", "w067215": "translationMatrix_entry",
    "v594492": "translateBox", "w319978": "translateBox_eq_sum",
    "w262619": "applyEnd", "v034729": "fullTranslation",
    "w397822": "fullTranslation_apply", "w219775": "evaluate_fullTranslation",
    "w531725": "translateBox_apply", "w168950": "translateBox_eq_of_evaluations",
    "w661392": "translateBox_zero", "w480371": "translationMatrix_zero",
    "w544399": "evaluateBox_add", "w807907": "evaluateBox_smul",
    "w104601": "exactTuples", "w940620": "translateBox_add",
    "w247034": "translateBox_mem_exactTuples", "w387751": "coeff_mem_of_translates",
    "w642434": "translate_mem_of_coeffs", "w032961": "mem_exactTuples_of_support",
    "w797285": "project_translated_coeff", "small": "innerBox",
    "w802350": "mem_innerBox", "v718188": "coefficientSpan",
    "w636166": "coeff_mem_coefficientSpan", "w576476": "coefficientSpan_le",
    "w855205": "exists_coefficientModel", "w513829": "hSupport", "w604799": "hInner", "w713276": "hNonzero",
}


def coefficient_names(directory):
    return validate_model(directory) | GRID_NAMES | EVAL_NAMES | TRANSLATION_NAMES | NAMES


def name_instance(code):
    return code.replace("instance (j s :", "instance instFintypeDegreeBox (j s :")


def coefficients(code, names, prefix):
    # Keep the ext tactic, Matrix.ext and Subtype.ext intact.
    code = re.sub(r"(?<![.\w])ext(?=,| [xz]\b| \{s)", "extendByZero", name_instance(code))
    body = rename(stripped(code), names, MODULE)
    shared = READING + ".LinearSystems"
    grid = shared + ".Coordinates.GaussianGrid"
    opened = ""
    if prefix == ISOLATED:
        opened = f"open {shared}\nopen {grid} (PrimeFieldClosure slotDepth)\n"
        body = body.replace("WittCoordinates.", shared + ".Coordinates.WittCoordinates.")
        body = body.replace("VectorPolynomials", grid + ".VectorPolynomials")
        # The carrier is shared. Rebuild its new projection in the isolated
        # namespace, and resolve every use explicitly to this copy.
        body = body.replace("CellGrid M", grid + ".CellGrid M")
        body = body.replace("w.coefficientProjection", "CellGrid.coefficientProjection w")
    return (f"noncomputable section\nnamespace {prefix}\n{opened}{ADDITIVE_INSTANCES}\n\n"
            f"-- Project 11 · {MODULE}\n{body}\n\nend {prefix}\nend\n")


def source_rows(code, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: (FILE, line) for line, item in index(FILE, text).items()}
    for line, item in index(EVALUATION, (ROOT / EVALUATION).read_text(encoding="utf-8")).items():
        if item[1].endswith((".zero_of_evaluations_zero", ".coeff_mem_span_range")):
            targets[item] = EVALUATION, line
    for line, (kind, name) in index(MODULE, name_instance(code)).items():
        target = READING + "." + rename(name, names | {"ext": "extendByZero"}, MODULE)
        file, loc = targets.pop((kind, target))
        if kind == "instance":
            name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped bounded coefficient declaration")


def comparisons(directory):
    names = coefficient_names(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check bounded coefficient ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    values = sum(r["kind"] in {"def", "instance"} for r in rows)
    return coefficients(code, names, ISOLATED) + check.replace("EXPECTED_VALUES", str(values))


SUITES = {TABLE: comparisons}
