"""Replay the full strip lift from P.M17319, including the earlier cell grid construction."""

import csv

from check_abc import BOX_FIELDS, CHECK_PAIRS, ROOT, original
from check_forward_grid import NAMES as FORWARD_NAMES
from check_gaussian_grid_lifts import NAMES as LIFT_NAMES
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped
from check_trace_grid import EXTRACTION_NAMES, grid_names
from check_trace_polynomials import operator_names

TABLE = "abc-strip-grid"
MODULE = "P.M17319"
FILE = "RationalAbc/LocalEstimate/StripGrid.lean"
MODEL = "RationalAbc/LocalEstimate/TraceModel.lean"
GRID = "RationalAbc/LocalEstimate/TraceGrid.lean"
NAMES = {
    "w577492": "gridIndex_error", "w556178": "le_scaledCoordinate_mul_add",
    "w698960": "reflected_coordinate_error", "w371369": "length_traceCell_le_one",
    "w099216": "weightedSum_indicator_first", "w073283": "measurable_label_window",
    "w752397": "gridSpace_le_trace", "w363813": "eventually_nonempty_stripGridLift",
    "w599326": "hWidth", "w643909": "hDefect", "w305471": "hWindow",
}
LOCAL = {"mono": "lift_mono", "top": "label_upper", "move": "move_integer"}


def strip_names(directory):
    return grid_names(directory) | EXTRACTION_NAMES | LIFT_NAMES | FORWARD_NAMES | BOX_FIELDS | NAMES


def strip_text(code, names, *, replay=False):
    # Use the existing estimate record in a fixed, explicit order. The
    # Gaussian grid replay checks its constructor and both copies of the
    # parameter fields using P.M31764.
    code = code.replace("P.v364617 j κ", "RationalAbcReading.LocalEstimate.BoxParameters.IsGood "
                        "⟨P.A, P.N, P.Δ, P.R, P.ε, P.r, P.s⟩ j κ")
    code = code.replace("  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.w641148])",
                        "  have hε : 0 < P.ε := hP.ε_pos\n"
                        "  have hεΔ : 8 ≤ P.ε * P.Δ := hP.w641148\n"
                        "  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hε).1 (by linarith [hεΔ])")
    code = code.replace("    have := hP.ε_pos\n    have := hP.r_pos", "    have hr : 0 < P.r := hP.r_pos")
    local = {k: "source_" + k for k in LOCAL} if replay else LOCAL
    for key, new in local.items():
        code = code.replace("private theorem " + key + " ", "private theorem " + new + " ")
    code = code.replace("g.mono", "g." + local["mono"])
    code = code.replace("top := top g", "top := " + local["top"] + " g")
    code = code.replace("move := move g", "move := " + local["move"] + " g")
    # The two strip fields share their codes with private lemmas.
    code = code.replace("w389415 :=", "le_lift :=").replace("w905240 :=", "lift_le :=")
    text = operator_names(rename(stripped(code), names, MODULE))
    return text.replace("hWitness : ∀ F", "hCommutes : ∀ F").replace("hWitness _ hF", "hCommutes _ hF")


def source_rows(code, names):
    targets = {}
    for file in (MODEL, GRID, FILE):
        text = (ROOT / file).read_text(encoding="utf-8")
        if file == MODEL:
            start = text.index("-- Project 11 · " + MODULE)
            stop = text.index("-- Project 11 · ", start + 1)
            text = f"namespace {READING}" + "\n" * text[:start].count("\n") + text[start:stop]
        for line, item in index(file, text).items():
            if item in targets:
                raise ValueError(f"Duplicate strip declaration {item}")
            targets[item] = file, line
    for line, (kind, name) in index(MODULE, code).items():
        target = READING + "." + rename(name, names | LOCAL, MODULE)
        file, loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError(f"Unmapped strip declarations {targets}")


def comparisons(directory):
    names = strip_names(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the strip lift ledger")
    # Distinguish every replayed declaration from the shared model. Keep
    # record projections unchanged when they have the same spelling.
    for row in rows:
        key = row["source_name"].rsplit(".", 1)[-1]
        if key not in LOCAL:
            names[key] = "source_" + key
    pairs = []
    for row in rows:
        name = rename(row["source_name"], names | {k: "source_" + k for k in LOCAL}, MODULE)
        pairs.append(f"(`{READING}.{name}, `{row['reading_name']})")
    body = strip_text(code, names, replay=True)
    return (f"noncomputable section\nnamespace {READING}\n{body}\nend {READING}\nend\n" +
            CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))


SUITES = {TABLE: comparisons}
