"""Compare P.M38138 on the projection to the underlying valued space."""

import csv
import re

from check_abc import ROOT, declarations, original
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import stripped, validate_model

MODULE = "P.M38138"
TABLE = "abc-residue-evaluation"
FILE = "RationalAbc/LocalEstimate/ResidueEvaluation.lean"
NAMES = {
    "w075803": "ResidueGeometry", "w080701": "Sampling", "w745122": "ResidueFamily",
    "w630197": "PrimeModel", "w131897": "Sample", "v011456": "substitute",
    "v350108": "joinList", "v978533": "meetList", "w816080": "LocalScales",
    "w257812": "CoordinateSteps", "w036615": "Digit", "v153197": "slot",
    "v879376": "level", "w536022": "ResidueLabel", "v099498": "shear",
    "o097893": "activeDigitCount", "v995607": "WeightedStep", "w616971": "residueStep",
    "w984794": "mapConstraint", "w907786": "diagonalStep", "v036057": "weightStep",
    "w305471": "pointStep", "w142726": "digitWindow", "v129527": "boundaryWord",
    "wt": "digitWeights", "G": "ResidueEvaluation", "w634623": "evalWord", "S": "constraintWord",
}


def translate(text, names):
    # W.M projects the model. The other M is a word cutting out the ambient space.
    text = text.replace(" w213904 ", " ")  # Unused import from the fixed-slot version.
    text = text.replace("def M :", "def envelope :").replace("M dep s", "envelope dep s")
    text = text.replace("w816080.M", "w816080.envelope")
    return re.sub(r"\b[a-zA-Z_][a-zA-Z_0-9]*\b", lambda m: names.get(m[0], m[0]), text)


def source_rows(source, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {(kind, name): line for line, (kind, name) in declarations(FILE, text).items()}
    for line, (kind, name) in declarations(MODULE, source).items():
        target = READING + "." + translate(name, names)
        yield dict(project="project-11", source_module=MODULE, source_line=line, source_name=name,
                   kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=targets.pop((kind, target)))
    if targets:
        raise ValueError("Unmapped residue evaluation declarations")


def comparisons(directory):
    names = validate_model(directory) | NAMES
    source = original(directory, MODULE)
    rows = list(source_rows(source, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the residue evaluation ledger")
    # Only the two evaluators mention W. The residue family and the output
    # depend on W through the single projection W.M, as in P.M46990:34–35.
    body = translate(stripped(source), names)
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    count = sum(r["kind"] in {"def", "abbrev"} for r in rows)
    check = check.replace("EXPECTED_VALUES", str(count))
    return (f"noncomputable section\nnamespace {ISOLATED}\n"
            f"open {READING} {READING}.PrimeGeometry\n{body}\nend {ISOLATED}\nend\n{check}")


SUITES = {TABLE: comparisons}
