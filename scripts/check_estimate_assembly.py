"""Reconstruct P.M57609 with fresh proposition names and compare all 35 declarations."""

from check_abc import CHECK_PAIRS, checked_pairs, declarations, original
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped, validate_model

TABLE = "abc-estimate-assembly"
NAMES = {
    "v159054": "traceCell", "v394629": "boxParameters", "v834982": "coordinatesOverSlots",
    "w213154": "thresholdJoin", "w451021": "polynomialConstraint", "w124723": "relaxAtom",
    "w427199": "traceSpace", "v616128": "gridIndex", "w592318": "Approximation",
    "v501792": "CellGrid", "w569137": "FiniteGridLift", "v737608": "ApproximateAction",
    "w885786": "auxiliaryHeight", "w879222": "logRadius", "w075803": "ResidueGeometry",
    "w080701": "Sampling", "w131897": "Sample", "w630197": "PrimeModel",
    "w745122": "ResidueFamily", "w704127": "GaussianData", "w281695": "gaussianModel",
    "w949381": "Vanishing", "w465421": "constraintSpace", "w300223": "perturbAtom",
    "w984794": "mapConstraint", "w779380": "GaussianGrid",
}


def local_statement(directory, names):
    """Replay the shape of the sampling premise, with its projected provider explicit."""
    names = names | {
        "w440257": "atomSpace", "w702044": "PrimeFieldClosure",
        "v350108": "joinList", "v364617": "boundedBy", "w816080": "LocalScales",
        "w877795": "LengthLaws", "w779380": "LocalEstimateAt",
        "w536022": "ResidueLabel", "w634623": "evalWord", "w369767": "UniformSample",
    }
    atoms = original(directory, "P.M35199", (34, 43)).replace("w080701.w702044", "PrimeFieldClosure")
    statement = original(directory, "P.M67108", (5, 8), (25, 31), (37, 52), (54, 61), (99, 99))
    # This checks every quantifier in LocalEstimateAt but does not replay the
    # construction of the Gaussian data or approximate grids in this premise.
    statement = statement.replace("w560388.v307400", "SamplingHypothesis")
    statement = statement.replace("G.", READING + ".PrimeGeometry.ResidueEvaluation.")
    statement = statement.replace("w667447.v364617", READING + ".PrimeGeometry.Constraint.boundedBy")
    targets = ["Vanishing.atomSpace", "Vanishing.constraintSpace",
               "Estimates.logRadius", "Estimates.auxiliaryHeight", "Estimates.thresholdJoin",
               "Estimates.perturbAtom", "Estimates.LengthLaws", "Estimates.LocalEstimateAt"]
    constants = ",\n    ".join("`" + READING + ".PrimeGeometry." + item for item in targets)
    check = TRANSPORT.replace("NAMES", constants).replace("THEOREM_INSTANCES", "")
    return "\n".join([
        "noncomputable section", "open scoped NNReal BigOperators", "namespace " + ISOLATED,
        "open " + READING, "open " + READING + ".PrimeGeometry (Constraint)",
        "open " + READING + ".PrimeGeometry.Estimates (SamplingHypothesis)",
        "open LinearSystems LinearSystems.Coordinates LinearSystems.Coordinates.GaussianGrid",
        "open LinearSystems.Coordinates.WittCoordinates LinearSystems.ResidueGeometry",
        "namespace PrimeGeometry.Vanishing", rename(atoms, names, "P.M35199"),
        "end PrimeGeometry.Vanishing", rename(statement, names, "P.M67108"),
        "end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", "7"),
    ])


def assembly_comparisons(directory):
    def source(module):
        return original(directory, module)

    module = "P.M57609"
    pairs = checked_pairs(source, TABLE + ".tsv", (module,))
    raw = source(module)
    names = validate_model(directory) | NAMES
    # Use the actual replayed hypotheses, including those in the common model.
    for _, name in declarations(module, raw).values():
        names.pop(name.split(".")[-1], None)
    # A namespace and the proposition applied to the height share a spelling.
    text = stripped(raw).replace("w779380 w885786", "LocalEstimateAt w885786")
    text = text.replace("G.w984794", "ResidueEvaluation.w984794")
    prefix = "RationalAbcReading.LocalGeometry"
    pairs = [pair.replace("(`w439130.w873140.", "(`" + prefix + ".PrimeGeometry.Estimates.")
             for pair in pairs]
    return "\n".join([local_statement(directory, names), "noncomputable section", "namespace " + prefix,
                      rename(text, names, module), "end " + prefix, "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: assembly_comparisons}
