"""Check the complete P.M83425 argument on the common projected grid data."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import index
from check_local_geometry import rename, stripped
from check_slot_polynomial import GRID

TABLE = "abc-grid-assembly"
FILE = "RationalAbc/LocalEstimate/GridAssembly.lean"
MODULE = "P.M83425"
NAMES = {
    "w028212": "nonnegativeIndicator_insert", "w219078": "twist_insert",
    "w957771": "twist_eq_of_agree", "v959090": "distinct_slots",
    "w466361": "productAction", "w688456": "productAction_val",
    "w538864": "productAction_inv", "w283598": "productAction_zero",
    "w192481": "blockPolynomial_product", "w515281": "product_stabilizes",
    "w141693": "product_commutes_sum", "w555855": "product_preserves_vertical",
    "w557474": "product_defect", "w511361": "twist_one_slot",
    "w596414": "twist_list", "w649090": "twist_all", "w717544": "eventual_approximation",
}
SHARED = {
    "w075803": "ResidueGeometry", "w745122": "ResidueFamily", "w630197": "PrimeModel", "w131897": "Sample",
    "w704127": "GridInputs", "w344779": "nonnegativeIndicator", "w616670": "twistedFiltration",
    "w657668": "twist_add", "v062926": "twist_fixed", "w807418": "down", "w928108": "distinct",
    "w891323": "SlotApproximation", "w846893": "WittCoordinates", "w300491": "CoordinateFamily",
    "w646443": "PrimeFieldClosure", "w763363": "orderedUnit", "w836132": "orderedProduct",
    "w242503": "orderedProduct_one", "Over": "SupportedOnSlot", "v897839": "SlotPolynomial",
    "w264495": "BlockPolynomial", "v688623": "of_eval", "w374477": "prod_mem_homogeneousActions",
    "w016867": "orderedProduct_mul", "Stab": "Stabilizes", "w742442": "prod_stabilizes",
    "w809559": "stabilizes", "w340883": "pairSum", "w509695": "commute_cell_of_stable",
    "w110173": "measurable_pairSum", "w544667": "cancels_sum", "v945542": "mapEnd",
    "w043260": "cancels_off", "w633124": "MapsSteps", "v308409": "inv", "w940374": "prod_mapsSteps",
    "w480367": "of_stable", "w881769": "inv_stabilizes", "v122109": "one", "w664217": "integerWittPoint",
    "w592318": "Approximation", "w582376": "poly", "w267827": "inverse_poly", "w608375": "inverse_poly",
    "w214993": "commutes_sum", "w308294": "preserves_vertical_cut", "w692588": "defect_bound",
    "w779923": "hPoly", "w403448": "hOther", "w433116": "offSlot",
}
OPENS = """open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators RationalAbcReading.Lifts.MetricCone
open Sampling SubmoduleModel"""


def body(source, teaching=False):
    text = stripped(source).split("open w903466 w357961.w080701\n", 1)[1]
    text = text.rsplit("end w357961.w560388.w779380", 1)[0]
    # The model and the first opposite pairs are projections of GridInputs.
    text = text.replace("d.v663616", "d.blocks.first").replace("d.w622778", "d.modelInputs.single_twist")
    text = text.replace("d.w281695", "d.modelInputs.model").replace("d.C.cell", "d.modelInputs.model.C.cell")
    text = text.replace("w560388.w846893", "w846893").replace("v879065 W.M", "W.M.toSubmoduleModel.endomorphismAlgebra")
    text = text.replace("(d.blocks.first β w).w746031", "cancelsAlong (d.blocks.first β w)")
    text = text.replace("(d.blocks.first β w).w911999", "cancelsAt (d.blocks.first β w)")
    # Expose the spectral calculus, including its one-coordinate projection.
    text = text.replace("w891323 (d.", "w891323 d.spectral (d.").replace("Over (d.", "Over d.spectral (d.")
    text = text.replace("d.modelInputs.model.w001824 d.w697426.w562258 d.w697426.w131698", "d.floor_product")
    text = text.replace("(d.blocks.first β 0).v780494 p D", "d.spectral.cut (d.blocks.first β 0) p D")
    text = text.replace("v897839 (d.blocks.first β 0) D", "v897839 W.M (d.spectral.cut (d.blocks.first β 0) p D)")
    text = text.replace("(w779923 β).w312987", "homogeneous_of_slot (j := j) (β := β) (w779923 β)")
    # Identify the second cell and the second twist separately, then
    # upgrade inclusion using the unit's length identity from P.M41338:18.
    text = text.replace("d.w697426.w361322, ← d.w544277 0", "d.second_cell, ← d.second_twist 0")
    text = text.replace("w481802", "ValuedSpace.eq_of_le_of_length_ge")
    text = text.replace("w221558 _ _", "length_mapEnd_unit (M := W.M) (w466361 u ξ) _")
    # P.M94311:198–200 is already expanded in the definition of MovesSteps.
    text = text.replace("(w117696.1 ((u β').w692588 (ξ β') (ε β'))).1", "((u β').defect (ξ β') (ε β')).1")
    text = text.replace("(w117696.1 ((u β).pt (z' β))).1", "((u β).pt (z' β)).1")
    text = text.replace("w811536 hp (d.b.X β) (d.b.w553964 β)", "d.eventual hp β")
    text = text.replace("d.w697426.w562258", "d.first_cell")
    text = text.replace("pt := fun z T a => const ▸ w649090 u (Nat.cast_nonneg _) z T a",
                        """pt := fun z T a => by
              rw [d.modelInputs.Y_eq, d.modelInputs.Y_eq, const]
              exact w649090 u (Nat.cast_nonneg _) z T a""")
    return rename(text, SHARED | NAMES if teaching else SHARED, MODULE).strip()


def target(name, teaching):
    local = name.split("w779380.")[1]
    return GRID + "." + rename(local, SHARED | NAMES if teaching else SHARED, MODULE)


def ledger(source):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for line, (kind, name) in index(MODULE, source).items():
        dest = target(name, True)
        new_kind, loc = targets.pop(dest)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped grid assembly declarations")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check grid assembly ledger")
    names = [(target(r["source_name"], False), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return "\n".join(["noncomputable section", "namespace " + GRID, OPENS,
                      body(source), "end " + GRID, "end", CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
