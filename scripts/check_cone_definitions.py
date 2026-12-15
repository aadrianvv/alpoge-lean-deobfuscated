"""Match the complete geodesic and cone definitions, including the existing lift library."""

import csv
import re

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import stripped

LIFTS = "RationalAbcReading.Lifts"
TABLE = "abc-cone-definitions"
FILES = ("MetricCone", "ConvexBalls", "Busemann", "ConeAlgebra", "ConeDefinitions")
MODULES = ("P.M08252", "P.M70436")
PREREQUISITES = ("P.M44698", "P.M27586")
NAMES = {
    "v767560": "HadamardSpace", "w323410": "exists_midpoint",
    "w372068": "GeodesicProof", "w092012": "Icc_subset_of_isClosed_midpoint",
    "w418262": "hbS", "w037192": "IsGeodesicPoint", "v528829": "dist_left_le",
    "v400569": "dist_right_le", "v930172": "dist_eq", "w357084": "isClosed_geodesicParams",
    "w685202": "exists_geodesic", "w838677": "exists_cn_point",
    "w281695": "geodesic", "w773463": "cn_inequality",
    "w258758": "GeodesicallyConvex", "w496661": "GeodesicallyConcave",
    "w248633": "ClosedConvex", "w901257": "inductiveMean",
    "w375085": "IsGeodesicRay", "w427330": "squaredDistanceLimit",
    "w903466": "MetricCone", "w889043": "dist_smul", "w373261": "dist_smul_ray",
    "w225675": "coneNorm", "w530770": "coneInner",
    "w062227": "FlatCone", "w478944": "IsConeOrthogonal", "w502595": "partialBoxSum",
}


def rename(text, prefix):
    names = NAMES | {"w357961": prefix}
    return re.sub(r"\b[wv][0-9]{6}\b", lambda match: names[match[0]], text)


def source_rows(archive):
    targets = {}
    for file in FILES:
        path = f"RationalAbc/Lifts/{file}.lean"
        for line, item in index(path, (ROOT / path).read_text(encoding="utf-8")).items():
            targets[item] = path, line
    for module in MODULES:
        for line, (kind, name) in index(module, archive[module]).items():
            target = rename(name, LIFTS)
            file, loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=file,
                       reading_line=loc)


def comparisons(directory):
    archive = {m: original(directory, m) for m in PREREQUISITES + MODULES}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the geodesic and metric cone ledger")
    blocks = ["noncomputable section"]
    for code in archive.values():
        # The public ClosedConvex structure names its third field nonempty.
        block = stripped(code).replace("  ne : K.Nonempty", "  nonempty : K.Nonempty")
        block = block.replace("open Filter Topology MeasureTheory", "open Filter Topology")
        blocks.extend(["section", rename(block, ISOLATED), "end"])
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace(READING, LIFTS).replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.extend(["end", check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows)))])
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
