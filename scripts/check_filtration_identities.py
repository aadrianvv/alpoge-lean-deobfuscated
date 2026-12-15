"""Replay the public indicator and opposition API on the isolated filtration cone."""

import csv

import check_filtration_opposition as opposition
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLE = "abc-filtration-identities"
FILE = "RationalAbc/LocalEstimate/FiltrationIdentities.lean"
MODULE = "P.M17602"
NAMES = {
    "w132437": "firstMoment_mono", "w586972": "opposite_smul",
    "v538817": "isCompl_of_no_atom", "w497637": "isCompl_iSup",
    "w572674": "coneInner_sum_nonpos", "w083920": "cancelsOnSteps_iff_orthogonal",
    "w478944": "IsConeOrthogonal", "w472739": "cancels_left",
    "w190929": "cancels_right", "w906249": "cancels_const", "w216329": "opposite_self",
    "w426290": "cancels_smul", "w867545": "cancels_box", "w651856": "closedConvex_cancels",
    "w248633": "ClosedConvex", "w076971": "closedConvex_orthogonal",
    "w305559": "smul_cancels", "v391426": "smul_left", "w527326": "undo_shift",
    "w772878": "pair_box", "w828581": "pair_shift", "w933315": "dist_box_right",
    "w184614": "box_assoc_right", "v084743": "box_assoc", "v193183": "box_right_injective",
    "w903514": "mapPreserving_smul", "w200962": "mapPreserving_zero",
    "w670827": "lipschitz_mapPreserving", "w327571": "dist_map_of_coneInner_eq",
    "w615912": "map_box_of_dist_eq", "w191633": "map_box_of_preserved_distance",
    "w749858": "map_box_of_coneInner_eq", "w371787": "isometry_mapPreserving",
    "w514415": "jointMeasure_mapPreserving", "w008466": "coneInner_mapPreserving",
    "w723331": "isometry_coneInner", "w464533": "mapPreserving_box",
    "w849514": "lipschitz_restrictInterval",
}
FACTS = {125: "instFactBotLE", 126: "instFactLETop"}


def named(code):
    lines = code.splitlines()
    for i, name in FACTS.items():
        if not lines[i - 1].startswith("instance (S : L) : Fact "):
            raise ValueError(f"Expected anonymous Fact instance at {MODULE}:{i}")
        lines[i - 1] = lines[i - 1].replace("instance (", f"instance {name} (", 1)
    # The external undo lemma has the same code as right cancellation here.
    # The orthogonality API distinguishes which argument is scaled.
    return ("\n".join(lines).replace("w478944.v193183", "w478944.undo")
            .replace("(h.w083920.1 hx).smul a", "(h.w083920.1 hx).smul_right a"))


def inputs(directory):
    names, blocks = opposition.inputs(directory)
    for _, modules in opposition.TABLES.values():
        blocks.append(cone_source({m: original(directory, m) for m in modules}, names, ISOLATED))
    return names | NAMES, blocks


def source_rows(code, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    for line, (kind, name) in index(MODULE, named(code)).items():
        target = READING + "." + rename(name, names, MODULE)
        loc = targets.pop((kind, target))
        if int(line) in FACTS:
            name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
            kind = "theorem instance"
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped filtration identities")


def comparisons(directory):
    names, blocks = inputs(directory)
    code = original(directory, MODULE)
    blocks.append(cone_source({MODULE: named(code)}, names, ISOLATED))
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check filtration identities ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    proofs = ", ".join("`" + r["reading_name"] for r in rows if r["kind"] == "theorem instance")
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proofs)
    blocks.append(check.replace("EXPECTED_VALUES", "0"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
