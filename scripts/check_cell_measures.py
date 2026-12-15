"""Replay the real level and cell measure constructions on the original filtration model."""

import csv

from check_abc import ROOT, original
from check_filtrations import BASE, LATTICE, bodies, render
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, slice_body, stripped, validate_model

TABLE = "abc-cell-measures"
FILE = "RationalAbc/LocalEstimate/CellMeasures.lean"
MODULES = ("P.M82246", "P.M94229")
NAMES = {
    "w960171": "CellConstruction", "w463649": "RealTails",
    "w680878": "tendsto_real_iInter", "w088697": "tendsto_tail_from_left",
    "w296224": "tendsto_tail_zero", "w576105": "tendsto_tail_full",
    "w370292": "integrableOn_mul_tail", "w214935": "isFiltration_of_tail",
    "w805982": "val_inf_add_le_of_disjoint", "w386380": "split_iff_val_le",
    "w612549": "split_inf", "w107972": "hValueAnti", "w573381": "hTail",
    "w776518": "hLayerCake", "w861866": "hTailFinite",
    "top": "thresholdSup", "w127697": "measurable_thresholdSup",
    "w610165": "le_thresholdSup", "w948866": "exists_rat_of_lt_thresholdSup",
    "w424546": "ae_thresholdSup_ne_bot", "w458480": "ae_mem_of_lt_thresholdSup",
    "w104098": "ae_thresholdSup_ne_top", "w247468": "exists_measurable_rational_cut",
    "v586620": "rnDerivSubgraph", "w555414": "measurableSet_rnDerivSubgraph",
    "w405734": "volume_subgraph_fiber", "w092184": "measure_rnDerivSubgraph",
    "w586379": "exists_measure_of_antitone_tails", "w118496": "measure_shifted_tail_le",
    "w821279": "disjointSlices", "w794563": "hDistinct", "w766448": "hMeasurable",
}


def source_rows(archive, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, code).items():
            target = READING + "." + rename(name, names, module)
            loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped cell measure declarations")


def cell_source(archive, names, prefix):
    body = render({m: stripped(code) for m, code in archive.items()}, names | NAMES, prefix)
    return body.replace("exact neg_le_neg (le_of_lt ht)", "exact neg_le_neg (Set.mem_Iio.mp ht).le") + "end\n"


def comparisons(directory):
    lattice = validate_model(directory)
    initial = {m: slice_body(directory, m, (), "") for m in LATTICE}
    names = lattice.copy()
    with (ROOT / "data/filtration-names.tsv").open(encoding="utf-8") as stream:
        names.update((r["original"], r["reading"]) for r in csv.DictReader(stream, delimiter="\t"))
    inputs = bodies({m: original(directory, m) for m in BASE})
    blocks = [render(initial, lattice, ISOLATED), "end", render(inputs, names, ISOLATED), "end"]
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(archive, names | NAMES))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the cell measure ledger")
    blocks.append(cell_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows))))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
