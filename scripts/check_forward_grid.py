"""Check the uniform forward grid lift, including both cardinality lemmas."""

import csv

from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_gaussian_grid_lifts import NAMES as LIFT_NAMES
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_grid_blocks import block_names
from check_local_geometry import rename, stripped

TABLE = "abc-forward-grid"
FILE = "RationalAbc/LocalEstimate/ForwardGrid.lean"
MODULE = "P.M21864"
NAMES = {
    "w789014": "card_degreeBox", "w829813": "card_degreeBox_pos",
    "w835659": "exists_forwardGridLift", "w373745": "hGrowth",
    "w885466": "RationalAbcReading.LocalEstimate.exists_box_with_small_growth",
}


def forward_names(directory):
    return block_names(directory) | LIFT_NAMES | NAMES


def forward_source(code, names, prefix):
    body = rename(stripped(code), names, MODULE)
    # The coordinate and degree definitions in LocalEstimate and in the
    # grid are definitionally equal. State the desired spelling before rw.
    body = body.replace("  rw [← card_degreeBox j s,", """
  change ({I : WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, WittCoordinates.slotDegree p I β ≤ s β + c * p ^ j β}.ncard : ℝ) ≤
    (1 + η) * {I : WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, WittCoordinates.slotDegree p I β ≤ s β}.ncard at hGrowth
  rw [← card_degreeBox j s,""")
    opened = ""
    if prefix == ISOLATED:
        shared = READING + ".LinearSystems"
        opened = f"open {shared}\nopen {shared}.Coordinates.GaussianGrid\n"
        body = body.replace("WittCoordinates.", shared + ".Coordinates.WittCoordinates.")
    return (f"noncomputable section\nnamespace {prefix}\n{opened}\n-- Project 11 · {MODULE}\n"
            f"{body}\n\nend {prefix}\nend\n")


def comparisons(directory):
    names = forward_names(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(FILE, {MODULE: code}, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the forward grid ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return forward_source(code, names, ISOLATED) + check.replace("EXPECTED_VALUES", "0")


SUITES = {TABLE: comparisons}
