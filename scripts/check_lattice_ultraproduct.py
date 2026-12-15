"""Replay the diagonal argument and metric ultraproduct of complete valued lattices."""

import csv

from check_abc import ROOT, original
from check_filtrations import LATTICE, render
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, slice_body, stripped, validate_model

TABLE = "abc-lattice-ultraproduct"
FILE = "RationalAbc/LocalEstimate/LatticeUltraproduct.lean"
MODULES = ("P.M95557", "P.M62246", "P.M97898")
NAMES = {
    "w973788": "realUltralimit", "w329950": "tendsto_realUltralimit",
    "w364654": "realUltralimit_eq", "w024202": "realUltralimit_congr",
    "w644400": "realUltralimit_const", "w550269": "extended_cutoff_aux",
    "w478472": "finite_cutoff_of_countably_incomplete", "w859952": "finite_cutoff_atTop",
    "w849696": "extended_cutoff", "w264725": "hInitialSegment",
    "w433123": "UltraproductConstruction", "w623087": "Equivalent",
    "v558824": "of_bound", "v425499": "of_eventuallyEq", "v479243": "sup_congr",
    "v467638": "inf_congr", "w110465": "distanceSetoid", "w824036": "MetricQuotient",
    "w172968": "mk_surjective", "w875217": "mk_eq_mk", "w319166": "mk_sup",
    "w950845": "mk_inf", "v500975": "quotientHom", "w500972": "mk_monotone",
    "w760578": "mk_le_of_eventually_le", "w836559": "diagonal_upper_bound",
    "w246584": "diagonal_lower_bound", "w775230": "monotone_representatives",
    "w876542": "antitone_representatives", "w114475": "tendsto_realUltralimit_val",
    "w466224": "tendsto_val", "w573381": "hValBound", "v105279": "down",
    "w717968": "valuedLattice", "v584202": "val_bot", "w278972": "completeValuedLattice",
    "v821677": "Ultraproduct", "w165905": "val_cls", "w406600": "exists_ultraproduct_of_eventually",
    "w544664": "exists_ultraproduct", "w670453": "tendsto_rel",
    "w595163": "cls_le_iff", "w987675": "cls_eq_of_eventuallyEq",
    "w263658": "cls_top", "w971601": "cls_bot", "w702817": "tendsto_totalValue",
    "w364122": "lift_bounded_maps", "w953035": "tendsto_latticeDistance",
}
ANONYMOUS = {
    59: "Max", 60: "Min", 65: "Lattice", 83: "BoundedOrder",
}


def named(module, text):
    if module == "P.M62246":
        lines = text.splitlines()
        for line, cls in ANONYMOUS.items():
            if not lines[line - 1].startswith(f"instance : {cls} "):
                raise ValueError(f"Expected {cls} instance at {module}:{line}")
            lines[line - 1] = lines[line - 1].replace("instance :", f"instance inst{cls}MetricQuotient :", 1)
        text = "\n".join(lines)
    return text


def source_rows(archive, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, named(module, code)).items():
            target = READING + "." + rename(name, names, module)
            loc = targets.pop((kind, target))
            if module == "P.M62246" and int(line) in ANONYMOUS:
                name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped ultraproduct declarations")


def ultraproduct_source(archive, names, prefix):
    source = {m: stripped(named(m, code)) for m, code in archive.items()}
    return render(source, names, prefix) + "end\n"


def comparisons(directory):
    lattice = validate_model(directory)
    initial = {m: slice_body(directory, m, (), "") for m in LATTICE}
    blocks = [render(initial, lattice, ISOLATED), "end"]
    archive = {m: original(directory, m) for m in MODULES}
    names = lattice | NAMES
    rows = list(source_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the ultraproduct ledger")
    blocks.append(ultraproduct_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(values)))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
