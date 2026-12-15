"""Replay P.M25686 over the projected functional calculus."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import index
from check_local_geometry import rename, stripped
from check_slot_polynomial import GRID

TABLE = "abc-slot-products"
FILE = "RationalAbc/LocalEstimate/SlotProducts.lean"
MODULE = "P.M25686"
NAMES = {
    "Over": "SupportedOnSlot", "v688623": "of_eval", "v308409": "inv",
    "v796371": "commute", "w809559": "stabilizes", "w881769": "inv_stabilizes",
    "w839227": "commute_of_stable_images", "w624607": "prod_pairwise_mul",
    "w742442": "prod_stabilizes", "w940374": "prod_mapsSteps", "w836132": "orderedProduct",
    "w242503": "orderedProduct_one", "w016867": "orderedProduct_mul",
    "w763363": "orderedUnit",
}
SHARED = {
    "w322504": "ValuedSpace", "w816164": "OppositePair", "w891323": "SlotApproximation",
    "w696799": "SingleSlot",
    "w807418": "down", "w067924": "commutes", "w006465": "stable", "w692588": "defect",
    "Stab": "Stabilizes", "v825352": "operatorImage", "w633124": "MapsSteps",
    "v122109": "one", "w480367": "of_stable",
}


def body(source, teaching=False):
    # The sole new parameter supplies the evaluation operation and
    # P.M39365:287. Projection, stability and product proofs are replayed.
    text = stripped(source).split("open w357961.w080701\n", 1)[1]
    text = text.rsplit("end w357961.w560388.w779380", 1)[0]
    text = text.replace("_root_.w357961.w560388.", "")
    text = text.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra").replace("M.F", "M.UnitFiltration")
    text = text.replace("\nsection Over", "\nvariable {C : SlotCalculus M}\n\nsection Over")
    text = text.replace("def Over (L", "def Over (C : SlotCalculus M) (L")
    text = text.replace("Over L", "Over C L").replace("Over (L", "Over C (L")
    text = text.replace("(L z).w697109", "C.commutesWith (L z)")
    text = text.replace("(L z).v688623 f", "C.eval (L z) f")
    text = text.replace("(L z).w746031", "cancelsAlong (L z)")
    text = text.replace("(L β z).w746031", "cancelsAlong (L β z)")
    text = text.replace("(L z).w911999", "cancelsAt (L z)")
    text = text.replace("w816164.w961386", "C.commute")
    text = text.replace("w891323 L D", "w891323 C L D")
    text = text.replace("w210015", "Sub.mapEnd_top_le_iff_left_mul")
    text = text.replace("w613999 φ e", "Sub.mapEnd_mul φ e (⊤ : M.Sub Unit)")
    text = text.replace("w613999 φ _", "Sub.mapEnd_mul φ _ (⊤ : M.Sub Unit)")
    text = text.replace("have w067924", "have hCommute").replace("w067924.eq", "hCommute.eq")
    if not teaching:
        text = text.replace("w891323.over ", "w891323.sourceOver ")
        text = text.replace("w891323.mono ", "w891323.sourceMono ")
    return rename(text, SHARED | NAMES if teaching else SHARED, MODULE).strip()


def name_in_grid(name, teaching):
    if "w891323." in name:
        key = name.split(".")[-1]
        if not teaching:
            key = {"over": "sourceOver", "mono": "sourceMono"}.get(key, key)
        local = "SlotApproximation." + key
    else:
        local = name.split("w779380.")[1]
    return GRID + "." + (rename(local, NAMES, MODULE) if teaching else local)


def ledger(source):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for line, (kind, name) in index(MODULE, source).items():
        name = name.split("_root_.")[-1]
        target = name_in_grid(name, True)
        new_kind, loc = targets.pop(target)
        if new_kind != kind:
            raise ValueError(f"Changed kind for {name}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped slot product declarations")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check slot product ledger")
    names = [(name_in_grid(r["source_name"], False), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return "\n".join(["noncomputable section", "namespace " + GRID, "open SubmoduleModel",
                      body(source), "end " + GRID, "end", CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
