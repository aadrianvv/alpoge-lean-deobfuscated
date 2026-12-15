"""Check all of P.M62496 against the same Witt coordinate types as the local lifts."""

import csv
import re

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import MODELS, rename, slice_body, stripped, validate_model

TABLE = "abc-witt-lift-data"
MODULE = "P.M62496"
MODEL = "RationalAbc/LocalEstimate/GeometryModel.lean"
FILE = "RationalAbc/LocalEstimate/WittLiftData.lean"
NAMES = {
    "w088082": "coordinateDepth", "v818239": "levelMoment",
    "w710721": "OperatorRepresentation", "w189907": "operatorDegreeSpan",
    "w406730": "scaledDegreeSpan", "w870149": "generator_mem",
}


def translate(code, names):
    code = re.sub(r"\bval\b", "operatorValue", code)
    code = re.sub(r"\bLift\b", "OperatorLift", code)
    return rename(code, names, MODULE)


def source_rows(archive, names):
    # Keep original line numbers in the shared geometry file.
    code = (ROOT / MODEL).read_text(encoding="utf-8")
    before, tag, rest = code.partition("-- Project 11 · P.M62496")
    if not tag:
        raise ValueError("Missing Witt duality section")
    prefix = "\n" * (before.count("\n") - 1) + f"namespace {READING}\n"
    model = prefix + tag + rest.split("-- Project 11 ·")[0]
    targets = {item: (MODEL, i) for i, item in index(MODEL, model).items()}
    for line, item in index(FILE, (ROOT / FILE).read_text(encoding="utf-8")).items():
        if item in targets:
            raise ValueError("Repeated Witt lift declaration")
        targets[item] = FILE, line
    for line, (kind, name) in index(MODULE, archive).items():
        target = READING + "." + translate(name, names)
        path, loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=path,
                   reading_line=loc)


def comparisons(directory):
    archive = original(directory, MODULE)
    names = validate_model(directory) | NAMES
    rows = list(source_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the Witt lift ledger")
    # Match the coordinate prefix used by GeometryModel. The later specialized
    # slot choices of P.M36453 do not occur in these declarations.
    (module, ranges, close), = (s for s in MODELS if s[0] == "P.M36453")
    coords = rename(slice_body(directory, module, ranges, close), names, module)
    blocks = [f"noncomputable section\nnamespace {ISOLATED}", "section", coords, "end",
              translate(stripped(archive), names), f"end {ISOLATED}\nend"]
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows))))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
