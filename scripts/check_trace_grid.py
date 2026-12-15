"""Compare P.M73290 over the grid extraction in P.M17319."""

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped
from check_relative import support
from check_trace_polynomials import POLYNOMIAL_NAMES, operator_names, polynomial_names


GRID_SUPPORT = (
    ("P.M31764", ((8, 12), (65, 66), (85, 85), (89, 90), (92, 92),
                  (97, 131), (147, 147), (165, 167)), ""),
    ("P.M31216", ((10, 15), (19, 20), (29, 40), (54, 60), (154, 154)), ""),
    ("P.M57609", ((3, 8), (15, 16), (21, 23), (103, 103), (130, 130)), ""),
)
GRID_NAMES = {
    "w710721": "OperatorRepresentation",
    "w441847": "floorCell", "w264495": "BlockPolynomial", "w592318": "Approximation",
    "v501792": "CellGrid", "w979351": "GradedAction", "w608375": "inverse_poly",
    "w214993": "commutes_sum", "w308294": "preserves_vertical_cut", "w692588": "defect_bound",
    "w803227": "invCoeffs", "w378219": "homogeneous", "w726233": "scaledCoordinate",
    "w569137": "FiniteGridLift", "v737608": "ApproximateAction", "w986717": "UniformLiftInput",
    "w221881": "ApproximateLiftInput", "w467843": "ApproximateLiftReduction",
    "w180387": "extractCellGrid",
}
EXTRACTION = (("P.M17319", ((11, 20), (32, 341), (529, 529)), ""),)
EXTRACTION_NAMES = {
    "w460749": "cell_mono", "w523802": "cell_projection", "w085141": "stable_iInter",
    "w471452": "stable_iUnion", "w055163": "stable_of_commute", "w700475": "measurable_first",
    "w185376": "measurable_second", "w532159": "stabilizes_pair", "w368920": "tracedCellProjection",
    "w430844": "tracedCellProjection_image", "w910426": "traceCell_mono_on_strip",
    "w976230": "projection_stabilizes_pair", "w709516": "traceProjection_zero",
    "w795903": "traceProjection_inter", "w118433": "traceProjection_union",
    "w793326": "traceProjection_congr", "w499190": "floorLabel", "v892529": "region",
    "w613863": "measurable_floorCell", "w573242": "measurable_region",
    "w964745": "region_singleton", "w433589": "region_union", "w753138": "disjoint_regions",
    "w516580": "strip_subset_box", "w004180": "region_box_inter", "w966477": "sum_grid_cells",
    "w510941": "mem_box_of_ne_zero", "w497879": "projectionFamily",
    "w927627": "sum_projectionFamily", "w454723": "cellGrading", "w201475": "cellGrading_apply",
    "w470109": "gridSpace_eq_traceCell", "w059339": "tracePolynomial", "w505976": "block_zero",
    "w213857": "preserves_pair", "v400669": "inverse_preserves_pair", "w386232": "inducedUnit",
    "w083833": "defect_zero", "w483221": "hFloorBounds", "w743629": "hSumStable",
    "w986635": "hSecondStable", "w779527": "hbIndex", "w986238": "haIndex",
    "m768693": "hInvs", "w871141": "hProd",
    # This occurrence constructs the record, so it needs the actual field.
    "w775305": "orthogonal",
}


def extraction_text(directory, names):
    text = operator_names(support(directory, names | EXTRACTION_NAMES, EXTRACTION))
    # The last part of P.M17319 now lives in StripGrid. Share the
    # region and strip facts it uses across the file boundary.
    for decl in ("theorem traceCell_mono_on_strip", "def region", "theorem measurable_region",
                 "def box", "theorem strip_subset_box"):
        text = text.replace("private " + decl + " ", decl + " ")
    return text.replace("hWitness : ∀ F", "hCommutes : ∀ F").replace("hWitness _ hF", "hCommutes _ hF")


def grid_names(directory):
    names = polynomial_names(directory) | POLYNOMIAL_NAMES | GRID_NAMES
    root = ROOT / "RationalAbc/LocalEstimate"
    if not (root / "GridActionModel.lean").read_text(encoding="utf-8").endswith(
            operator_names(support(directory, names, GRID_SUPPORT))):
        raise ValueError("Check the grid action model")
    if not (root / "TraceGrid.lean").read_text(encoding="utf-8").endswith(extraction_text(directory, names)):
        raise ValueError("Check the grid extraction")
    return names


def grid_comparisons(directory):
    module = "P.M73290"

    def source(name):
        return original(directory, name)

    pairs = checked_pairs(source, "abc-trace-grid.tsv", (module,))
    names = grid_names(directory)
    names.pop("v693254")  # A different lift_bot was proved in P.M24813.
    pairs = [pair.replace("(`w439130.w873140.", "(`RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates.")
             .replace(".w569137.", ".FiniteGridLift.") for pair in pairs]
    text = rename(stripped(source(module)), names, module)
    return "\n".join(["noncomputable section", "namespace RationalAbcReading.LocalGeometry", text,
                      "end RationalAbcReading.LocalGeometry", "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {"abc-trace-grid": grid_comparisons}
