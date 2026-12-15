"""Compare the scale laws on the common Gaussian data and residue-family interfaces."""

import csv
import re

from check_abc import ROOT, declarations, original
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import stripped, validate_model
from check_residue_evaluation import NAMES as RESIDUE_NAMES

TABLE = "abc-scale-comparison"
FILES = {"P.M60705": "ScaleCompatibility", "P.M04007": "ScaleComparison"}
NAMES = RESIDUE_NAMES | {
    "v129527": "CoordPolynomial", "v834982": "coordinatesOverSlots", "w018541": "ScaleCompatibility",
    "w053617": "translatedWeightAbove_residue", "w065145": "shear_eq_twist",
    "w070249": "weightedSum_second", "w081182": "cell_exists_le", "w099110": "measurableSet_diagonal",
    "w110173": "measurable_pairSum", "w136967": "residueStep_eq_Y", "w148012": "eval_inf",
    "w156008": "eval_boundary", "w224430": "eval_envelope", "w229157": "eval_weight_constraint",
    "w281695": "gaussianModel", "w304597": "pairedWeights", "w305633": "hTotalMeasurable",
    "w325544": "eval_sup", "w328088": "eval_atom", "w350706": "representative_modEq",
    "w352401": "measurable_outerRegion", "w436391": "twistResidues", "w510021": "weightedSum_diagonal",
    "w510181": "secondStep_cell", "w551529": "measurableSet_second", "w551690": "le_cell_forall",
    "w578199": "hDepth", "w678253": "diagonalStep_cell", "w701610": "residueStep_zero",
    "w702044": "PrimeFieldClosure", "w704127": "GaussianData", "w706693": "cell_biInter",
    "w707343": "eval_point_constraint", "w738162": "PairCoordinates", "w741909": "hDiagonalMeasurable",
    "w762771": "scaleCompatibility", "w764462": "ScaleComparison", "w791593": "le_eval_envelope",
    "w831099": "activeDigitCount_eq", "w858378": "cell_biUnion", "w940768": "le_eval_meetList",
    "w945229": "eval_joinList_le", "w987732": "digitWeights_eq_paired",
}


def translate(text, names):
    # The boundary word, space and polynomial use the same source token.
    for before, after in (
        ("w816080.M", "LocalScales.envelope"), ("w816080.S", "LocalScales.constraintWord"),
        ("w816080.v129527", "LocalScales.boundaryWord"),
        ("w207321.v129527", "GaussianModel.boundarySpace"),
        ("w281695.v129527", "gaussianModel.boundarySpace"),
        ("w080701.w702044", "PrimeFieldClosure"),
        ("w560388.w846893.w958461", "RationalAbcReading.LocalEstimate.translatedWeightAbove_eq"),
        ("w560388.w846893.w049429", "RationalAbcReading.LocalEstimate.truncate_integerWittPoint_eq"),
    ):
        text = text.replace(before, after)
    return re.sub(r"\b(?:[wvo]\d{6}|G|wt)\b", lambda m: names[m[0]], text)


def replay(archive, names):
    # Open the shared Gaussian namespace above, omitting the explicit list
    # which also contains names unused by the scale interface.
    schema = re.sub(r"open w357961.w560388.w779380 [^)]*\)", "", stripped(archive["P.M60705"]))
    proof = stripped(archive["P.M04007"])
    # The model evaluation is an explicit field on the common data. The
    # original constructs the model and reduces this identity by definition.
    proof = proof.replace("rw [w065145, w987732]", "rw [w065145, w987732, d.Y_eq]")
    # Supply both integer arguments when crossing the two spellings of the Witt point.
    proof = proof.replace("w049429 (w350706 (w578199 l) _).symm", """w049429
      (p := p) (S := PrimeFieldClosure p) (z := y)
      (z' := fun t => ((y t : ZMod (p ^ n)).val : ℤ)) (l := l) (n := dep l)
      (w350706 (w578199 l) (y l)).symm""")
    return translate(schema + "\n" + proof, names)


def ledger(archive, names):
    for module, source in archive.items():
        file = "RationalAbc/LocalEstimate/" + FILES[module] + ".lean"
        targets = {data: line for line, data in declarations(file, (ROOT / file).read_text(encoding="utf-8")).items()}
        for line, (kind, name) in declarations(module, source).items():
            target = READING + "." + translate(name, names)
            yield dict(project="project-11", source_module=module, source_line=line, source_name=name,
                       kind=kind, reading_name=target, reading_file=file,
                       reading_line=targets.pop((kind, target)))


def comparisons(directory):
    names = validate_model(directory) | NAMES
    archive = {module: original(directory, module) for module in FILES}
    rows = list(ledger(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError(f"Stale or incomplete ledger for {TABLE}")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("THEOREM_INSTANCES", "").replace("NAMES", targets)
    body = replay(archive, names)
    return (f"noncomputable section\nnamespace {ISOLATED}\n"
            f"open {READING} {READING}.PrimeGeometry {READING}.PrimeGeometry.ResidueEvaluation\n"
            f"open {READING}.LinearSystems.Coordinates.GaussianGrid\n{body}\nend {ISOLATED}\nend\n"
            + check.replace("EXPECTED_VALUES", "0"))


SUITES = {TABLE: comparisons}
