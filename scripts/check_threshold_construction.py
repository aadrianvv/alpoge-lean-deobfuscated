"""Compare all 23 declarations of P.M86419 on the projected block and grid interfaces."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_assembly import declaration
from check_local_geometry import rename
from check_residue_selectors import NAMES as SELECTORS

TABLE = "abc-threshold-construction"
MODULE = "P.M86419"
FOLDER = "RationalAbc/LocalEstimate/"
BLOCKS = FOLDER + "ThresholdBlocks.lean"
PROOF = FOLDER + "ThresholdConstruction.lean"
SCALAR = FOLDER + "ThresholdRegression.lean"
REPLAY = "RationalAbcReading.ThresholdReplay"
NAMES = SELECTORS | {
    "w087527": "first_level_image", "w650873": "second_level_image",
    "w893622": "translated_first", "w316009": "first_at_zero",
    "w145913": "coordinateFiltration", "w895350": "coordinate_up",
    "w821863": "flatCells", "w011955": "coordinate_lifts", "w151097": "weighted_gaussian",
    "w860880": "coordinate_covariance", "w181059": "thresholdWeights",
    "w348238": "shift_add_first", "w867545": "threshold_flat_respects",
    "w748880": "pairPredictor", "w548846": "pairPredictor_apply",
    "w495603": "selector_threshold_pairing", "w702596": "threshold_covariance",
    "w143153": "threshold_variance", "w523688": "pairPredictor_variance",
    "w430833": "threshold_respects", "w570769": "threshold_contains",
    "w788938": "threshold_tail", "w514697": "threshold_extension",
    "w816164": "OppositePair", "v663616": "first", "v598741": "second",
    "v642264": "levelSpan", "v663444": "basisVector",
    "w420018": "MeasureLattice", "v663963": "pushforward", "flat": "flattenPairs",
    "w499190": "levelFiltration", "v645707": "CenteredGaussian", "w225675": "coneNorm",
    "w911999": "RespectsCells", "w616670": "twistedFiltration", "v080436": "PairSample",
    "w553964": "subspaceLength", "w098100": "ThresholdExtensionInput",
    "w704127": "GaussianData", "v868193": "ModelWithTails",
    "tow207321": "toGaussianModel", "w281695": "gaussianModel",
}


def ledger(code):
    targets = {}
    for file in [BLOCKS, SCALAR, PROOF]:
        for loc, (kind, name) in index(file, (ROOT / file).read_text(encoding="utf-8")).items():
            key = name.split(".")[-1]
            if key in targets:
                raise ValueError(f"Repeated threshold name {key}")
            targets[key] = (kind, name, file, loc)
    for line, (kind, name) in index(MODULE, code).items():
        key = NAMES[name.split(".")[-1]]
        new_kind, target, file, loc = targets.pop(key)
        if new_kind != kind:
            raise ValueError(f"Changed declaration kind at {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)


# P.M86419:23–52 on the two image projections from P.M30832:93–104.
# The source's second coordinate uses a definitional equality. BlockImages
# exposes it as second_span, so the last branch composes it explicitly.
BLOCK_PROOFS = {
    23: " := d.first_level_image β hi",
    32: " := d.second_level_image β hi",
    38: " := d.translated_first β z",
    42: " := d.first_at_zero β",
    50: "\n  | (β, false) => (first_at_zero d β).trans (first_level_image d β le_rfl)"
        "\n  | (β, true) => (d.second_span β).trans (second_level_image d β le_rfl)",
}


def projected(text):
    text = text.replace("w169362 (d.b.w553964 β)", "d.intoAmbient β")
    text = text.replace("(d.b.X β).ζ", "d.assign β").replace("d.C", "d.gaussianModel.C")
    text = text.replace("d.v402590 β", "shiftFiltration ζ j E β")
    if 'shiftFiltration' in text:
        text = text.replace("(d.v663616 β 0).up", "ζ E (levelSelector n (β, false) (j β + 1))")
    return rename(text, NAMES, MODULE)


def archived_statement(code, line):
    head = declaration(code, line).split(" :=", 1)[0]
    if line == 50:
        head = head.split("\n  |")[0]
    return projected(head)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check threshold construction ledger")
    formulas = projected(original(directory, "P.M57609", (12, 14)))
    variables = projected(original(directory, MODULE, (17, 18)))
    blocks = [f"""noncomputable section
namespace {REPLAY}
open Filter Topology MeasureTheory ProbabilityTheory RationalAbcReading.Lifts
open MetricCone
open scoped NNReal BigOperators
open RationalAbcReading.LocalEstimate (flattenPairs pair_threshold_tail)
open {READING} {READING}.LinearSystems
open {READING}.PrimeGeometry.Estimates (ModelWithTails)
open {READING}.LinearSystems.Coordinates
open {READING}.LinearSystems.Coordinates.GaussianGrid
open {READING}.LinearSystems.Coordinates.GaussianGrid.Selectors
open {READING}.LinearSystems.Sampling {READING}.LinearSystems.ValuedSpace
{formulas}
section Threshold
{variables}
section Block
variable (d : BlockImages ζ κ j E)
"""]
    text = (ROOT / PROOF).read_text(encoding="utf-8")
    # Replay the three new helpers that recover the coordinate cells
    # directly from zero_eq_cell, then check the original L² conclusion.
    helpers = text[text.index("omit [Fact p.Prime]"):text.index("-- Lines 54–66.")]
    pairs = []
    for row in rows:
        line = int(row["source_line"])
        name = row["reading_name"].split(".")[-1]
        pairs.append(f"(`{REPLAY}.{name}, `{row['reading_name']})")
        if line == 54:
            blocks += ["end Block", projected(original(directory, MODULE, (21, 21))), helpers]
        if line == 196:
            blocks.append("end Threshold")
        if line == 147:
            # The archive declares κ before σ, whereas ThresholdRegression
            # binds κ after j. Give the same implicit binder last here so
            # both types compare in the reading's argument order.
            scalar = projected(declaration(source, line))
            blocks.append(scalar.replace("pairPredictor_variance (β", "pairPredictor_variance {κ : ℝ} (β"))
            continue
        if row["kind"] == "def" or row["reading_file"] == SCALAR:
            blocks.append(projected(declaration(source, line)))
            continue
        head = archived_statement(source, line)
        if line in BLOCK_PROOFS:
            blocks.append(head + BLOCK_PROOFS[line])
            continue
        # The theorem type is from the archive. Supply the corresponding
        # proof from the translation to check this type independently.
        proof = declaration(text, int(row["reading_line"])).split(" :=", 1)[1]
        if line in (69, 76, 88, 112, 122, 136):
            blocks.append("include d in")
        if line in (155, 162, 168):
            # The target uses a single weight instead of a sum of two
            # filtrations. Also reprove the sum version by rewriting.
            summed = "(shiftFiltration ζ j E β ⊞₂ ζ E (levelSelector n (β, false) (j β + 1)))"
            shifted = "(twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c'"
            adapted = head.replace(summed, "(ζ E (thresholdWeights n j β))")
            adapted = adapted.replace(shifted, "d.gaussianModel.Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c'")
            blocks.append(adapted + " :=" + proof)
            args = {155: "β c", 162: "β c c'", 168: "β A c s hA hs h"}[line]
            rewrite = "shift_add_first d" + (", ← d.Y_eq" if line == 162 else "")
            blocks.append(head.replace(name, name + "_sum", 1)
                          + f" := by\n  rw [{rewrite}]\n  exact {name} d {args}")
        else:
            blocks.append(head + " :=" + proof)
    blocks.append(f"end {REPLAY}\nend")
    # Compare the projected P.M57609:12–14 definition, as well as all
    # proofs and all four actual definitions belonging to P.M86419.
    target = READING + ".PrimeGeometry.Estimates.ThresholdExtensionInput"
    single = f"(`{REPLAY}.ThresholdExtensionInput, `{target})"
    blocks.append(CHECK_PAIRS.replace("PAIRS", single))
    blocks.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n\n".join(blocks)


SUITES = {TABLE: comparisons}
