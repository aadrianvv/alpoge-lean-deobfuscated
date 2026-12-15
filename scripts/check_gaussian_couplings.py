"""Replay P.M30217 with genuine Gaussian filtration and moment predicates."""

import csv

import check_cell_filtrations as cells
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLE = "abc-gaussian-couplings"
FILE = "RationalAbc/LocalEstimate/GaussianCouplings.lean"
MODULE = "P.M30217"
NAMES = {
    "v645707": "CenteredGaussian", "w080701": "Sampling", "w523772": "EvenMomentBound",
    "v878938": "GaussianLaws", "w946560": "gaussian_linear_combination",
    "w404325": "integral_sq_gaussian", "w144996": "gaussian_map_scale",
    "w713697": "measure_eq_pi_gaussian_of_projections",
    "w575245": "of_law", "v570375": "no_atoms", "w997410": "evenMomentBound",
    "w462433": "standard_normal_even_moment", "w977512": "integrable_standard_normal_power",
    "w603284": "levelFiltration_sum", "w230211": "isProbabilityMeasure_of_totalValue",
    "w723610": "jointMeasure_of_cell_rectangles", "w682214": "distribution_shifted_sum",
    "w806029": "WeightedCoordinates", "w314459": "exists_weighted_coordinate",
    "w658807": "integral_mul_coordinate", "w686169": "exists_gaussian_coupling",
    "w987722": "hProbability", "w351761": "hXX", "w594299": "hZX", "w476996": "hZZ",
    "w019764": "measure_eq_pi_of_orthogonal", "w286025": "gaussian_box_smul_opposite",
    "w957648": "exists_joint_cells", "w638511": "exists_coordinate_Lp",
    "w990904": "hSplit", "w777676": "hNegLevel",
}


def coupling_code(code):
    # C.w723610 is the measure lattice theorem, not the private local helper.
    # Reuse the right fold from P.M28661:28 and unfold it at the singleton.
    return (code.replace("C.w723610", "C.jointMeasure_levelFiltration")
            .replace("w080701.w381257", "ShiftedBoxEstimate.coneSum")
            .replace("simpa using h b (a ())", "simpa [ShiftedBoxEstimate.coneSum] using h b (a ())"))


def coupling_source(directory, names, prefix):
    content = {MODULE: coupling_code(original(directory, MODULE))}
    bounds = original(directory, "P.M79179", (32, 33))
    front = [f"noncomputable section\nnamespace {prefix}",
             "open MeasureTheory ProbabilityTheory RationalAbcReading.Lifts\nopen MetricCone"]
    if prefix == ISOLATED:
        front.append(f"open {READING}.LinearSystems {READING}.LinearSystems.Coordinates")
        normal = original(directory, "P.M30832", (50, 50))
        front.append("namespace LinearSystems.Coordinates\n" + rename(normal, names, "P.M30832")
                     + "\nend LinearSystems.Coordinates")
    front.append("-- Project 11 · P.M79179 · lines 32–33\nnamespace LinearSystems.Sampling\n"
                 + rename(bounds, names, "P.M79179") + "\nend LinearSystems.Sampling")
    front.append(f"end {prefix}\nend")
    body = cone_source(content, names, prefix)
    scope = "open RationalAbcReading.Lifts RationalAbcReading.Preliminary.GaussianHeight"
    if prefix == ISOLATED:
        scope += f" {READING}.LinearSystems {READING}.LinearSystems.Coordinates"
    return "\n\n".join(front) + "\n\n" + body.replace("open RationalAbcReading.Lifts", scope)


def ledger(code, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    targets.pop(("def", READING + ".LinearSystems.Sampling.EvenMomentBound"))
    for line, (kind, name) in index(MODULE, code).items():
        target = READING + "." + rename(name, names, MODULE)
        loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped Gaussian couplings")


def comparisons(directory):
    names = cells.inputs(directory)[0] | NAMES
    rows = list(ledger(original(directory, MODULE), names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check Gaussian couplings ledger")
    inputs = ("LinearSystems.Coordinates.CenteredGaussian", "LinearSystems.Sampling.EvenMomentBound")
    support = ", ".join("`" + READING + "." + name for name in inputs)
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("THEOREM_INSTANCES", "")
    return (coupling_source(directory, names, ISOLATED)
            + check.replace("NAMES", support).replace("EXPECTED_VALUES", "2")
            + check.replace("NAMES", targets).replace("EXPECTED_VALUES", "0"))


SUITES = {TABLE: comparisons}
