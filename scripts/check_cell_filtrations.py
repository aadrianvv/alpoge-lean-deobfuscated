"""Replay the L² cell construction, including the shared MeasureLattice declarations."""

import csv

import check_cell_measures as cuts
import check_filtration_approximation as approximation
import check_moments_embedding as support
from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLE = "abc-cell-filtrations"
MODULE = "P.M25147"
MODEL = "RationalAbc/LocalEstimate/GeometryModel.lean"
FILE = "RationalAbc/LocalEstimate/CellFiltrations.lean"
NAMES = {
    "w927027": "cell_mono", "w559314": "cell_eq_of_ae_eq", "w948958": "totalValue_eq_mass",
    "w644102": "cell_iUnion", "w067334": "cell_iInter",
    "w696542": "isFiltration_of_measurable", "w499190": "levelFiltration",
    "w871590": "step_levelFiltration", "v538031": "measurableSet_superlevel",
    "v153612": "exists_measurable_representative", "w799964": "aemeasurable_pair",
    "w723610": "jointMeasure_levelFiltration", "w964579": "distribution_levelFiltration",
    "w374301": "isometry_levelFiltration", "w020489": "levelFiltration_zero",
    "w477466": "levelFiltration_formulas", "w246466": "levelFiltration_add",
    "w308769": "levelFiltration_smul", "w744208": "coneInner_levelFiltration",
    "w966982": "opposite_levelFiltration", "w104392": "cancels_levelFiltration",
    "w911999": "RespectsCells", "w811434": "val_cell_le_split",
    "w273484": "val_cell_union_ge", "w964109": "exists_dominated_measure",
    "w799746": "coneInner_indicator_eq_integral_of_dominated",
    "w023243": "respectsCells_iff_cancels", "w699717": "respectsCells_step_box",
    "w552288": "ShiftedLaw", "w682214": "distribution_shifted",
    "w172046": "measure_shifted_cell_le", "w451812": "measure_shifted_cell",
    "w255103": "exists_joint_extension", "w160584": "shift_add_and_respectsCells",
    "v878620": "mapLattice", "v663963": "pushforward", "w573381": "hVal",
    "w160708": "hfRep", "w263609": "hRect", "w407266": "hShifted",
    "w820286": "outside", "w821279": "hDisjoint", "w247268": "exists_measure_of_dominated_additive",
    "w345123": "ConeEmbedding.map_add_inner_smul",
}


def distinguish(code):
    # The global cancellation predicate and its splitting criterion have
    # the same codes as two distinct MeasureLattice declarations.
    return (code.replace("w560912.w911999", "w560912.CancelsOnIndicator")
            .replace("(C.w966982 f).w023243", "(C.w966982 f).cancelsOnIndicator_iff_split"))


def inputs(directory):
    names, blocks = approximation.inputs(directory)
    archive = {m: original(directory, m) for m in approximation.MODULES}
    blocks.append(cone_source(archive, names, ISOLATED))
    blocks.append(cuts.cell_source({m: original(directory, m) for m in cuts.MODULES}, names, ISOLATED))
    for module in support.FILES:
        blocks.append(support.source_block(module, original(directory, module), ISOLATED))
    return names | {k: v for k, v in cuts.NAMES.items() if k != "top"} | NAMES, blocks


def source_rows(code, names):
    model = (ROOT / MODEL).read_text(encoding="utf-8")
    start = model.index("-- Project 11 · " + MODULE)
    stop = model.index("-- Project 11 · ", start + 1)
    prefix = f"namespace {READING}" + "\n" * model[:start].count("\n")
    targets = {item: (MODEL, line) for line, item in index(MODEL, prefix + model[start:stop]).items()}
    for line, item in index(FILE, (ROOT / FILE).read_text(encoding="utf-8")).items():
        if item in targets:
            raise ValueError(f"Repeated cell declaration {item}")
        targets[item] = FILE, line
    for line, (kind, name) in index(MODULE, code).items():
        target = READING + "." + rename(name, names, MODULE)
        file, loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped cell filtration declarations")


def comparisons(directory):
    names, blocks = inputs(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check cell filtration ledger")
    blocks.append(cone_source({MODULE: distinguish(code)}, names, ISOLATED))
    # Generated auxiliaries such as levelFiltration._proof_2 need not denote
    # the same proof on the two carriers. Re-elaborate the three constructions
    # from the archive on the common MeasureLattice and filtration types, then
    # compare directly without renaming any generated proof constants.
    shared = original(directory, MODULE, (11, 15), (26, 28), (87, 87), (271, 289))
    direct = {"w499190", "v878620", "v663963"}
    aliases = {k: "source_" + names[k] for k in direct}
    blocks.append(cone_source({MODULE: shared}, names | aliases, READING))
    pairs = []
    remaining = []
    for r in rows:
        key = r["source_name"].split(".")[-1]
        if key in direct:
            target = r["reading_name"]
            source = target.rsplit(".", 1)[0] + "." + aliases[key]
            pairs.append(f"(`{source}, `{target})")
        else:
            remaining.append(r)
    if len(pairs) != len(direct):
        raise ValueError("Missing shared-carrier replay")
    blocks.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    rows = remaining
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows))))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
