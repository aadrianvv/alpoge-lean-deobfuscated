"""Replay P.M31764 on the concrete grid and compare both box parameter models."""

import csv

from check_abc import BOX_FIELDS, ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped, validate_model
from check_trace_cells import TRACE_NAMES
from check_trace_grid import GRID_NAMES
from check_trace_polynomials import EVAL_NAMES, operator_names

TABLE = "abc-gaussian-grid-lifts"
MODULE = "P.M31764"
FILE = "RationalAbc/LocalEstimate/GaussianGridLifts.lean"
GRID = ".LinearSystems.Coordinates.GaussianGrid"
ESTIMATES = "RationalAbcReading.LocalEstimate"
NAMES = {
    "v129527": "boundarySpace", "w040854": "secondCylinder", "w533395": "reflectedCylinder",
    "v364617": "IsGood", "w799124": "cutSimplex", "w790592": "simplex",
    "w702372": "retainedLength", "w277862": "ForwardGridLift", "v974137": "StripGridLift",
    "w649978": "length_lower", "w459166": "length_upper", "w575121": "le_lift",
    "w380272": "lift_le", "w389415": "le_lift", "w905240": "lift_le",
}
PROVIDERS = ("GeometryModel", "TraceModel", "TraceEvaluation", "GridActionModel",
             "GaussianGridLifts", "FlatBoxes", "BoxGrowth")


def lift_names(directory):
    return validate_model(directory) | TRACE_NAMES | EVAL_NAMES | GRID_NAMES | BOX_FIELDS | NAMES


def source_rows(code, names):
    targets = {}
    for module in PROVIDERS:
        file = f"RationalAbc/LocalEstimate/{module}.lean"
        text = (ROOT / file).read_text(encoding="utf-8")
        if module == "GeometryModel":
            start = text.index("-- Project 11 · " + MODULE)
            stop = text.index("-- Project 11 · ", start + 1)
            text = f"namespace {READING}" + "\n" * text[:start].count("\n") + text[start:stop]
        for line, item in index(file, text).items():
            if item in targets:
                raise ValueError(f"Repeated Gaussian grid declaration {item}")
            targets[item] = file, line
    for line, (kind, name) in index(MODULE, code).items():
        target = READING + "." + rename(name, names, MODULE)
        if 41 <= int(line) <= 62:
            target = target.replace(READING + GRID, ESTIMATES)
        file, loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if any(file == FILE for file, _ in targets.values()):
        raise ValueError("Unmapped Gaussian lift declaration")


def transport(rows):
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    values = sum(r["kind"] in {"def", "abbrev"} for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return check.replace("EXPECTED_VALUES", str(values))


def estimate_transport(rows):
    # The local estimate proofs use a second copy of BoxParameters.
    # Compare that copy and all five helper definitions as well as the
    # cylinders, IsGood and the two simplices that live only there.
    helpers = ["PairSample", "gaussianPairs", "pairSum", "BoxParameters",
               "BoxParameters.strip", "BoxParameters.y"]
    context = [dict(reading_name=ESTIMATES + "." + name,
                    kind="structure" if name == "BoxParameters" else "def") for name in helpers]
    check = transport(rows + context).replace(ISOLATED, ISOLATED + GRID).replace(READING, ESTIMATES)
    strip = ESTIMATES + ".BoxParameters.strip"
    uncut = ISOLATED + GRID + ".BoxParameters.uncutStrip"
    return (check.replace("if src.isPrefixOf user then",
                          f"if user == `{uncut} then `{strip} else if src.isPrefixOf user then")
            .replace("let a := lookup (name.replacePrefix dst src)",
                     f"let a := if name == `{strip} then `{uncut} else lookup (name.replacePrefix dst src)"))


def comparisons(directory):
    names = lift_names(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the Gaussian grid ledger")
    body = operator_names(rename(stripped(code), names, MODULE))
    shared = READING + ".LinearSystems"
    body = body.replace("WittCoordinates.", shared + ".Coordinates.WittCoordinates.")
    geometry = [r for r in rows if r["reading_name"].startswith(READING + ".")]
    estimates = [r for r in rows if r["reading_name"].startswith(ESTIMATES + ".")]
    return (f"noncomputable section\nnamespace {ISOLATED}\nopen {shared}\n"
            f"open {READING}{GRID} (GridProjections)\n{body}\nend {ISOLATED}\nend\n"
            + transport(geometry) + estimate_transport(estimates))


SUITES = {TABLE: comparisons}
