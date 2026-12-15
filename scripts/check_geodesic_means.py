"""Replay the six complete metric product, projection and barycenter modules."""

import csv
import re

from check_abc import ROOT, original
from check_geodesic_inequalities import (LIFTS, NAMES as GEODESIC_NAMES, ORDER as GEODESICS,
                                        compare, rename, source_block)
from check_geometry_support import ISOLATED, index
from check_local_geometry import stripped

TABLE = "abc-geodesic-means"
FILE = "RationalAbc/Lifts/GeodesicMeans.lean"
MODULES = ("P.M08834", "P.M44549", "P.M17783", "P.M53316", "P.M89110", "P.M09709")
NAMES = GEODESIC_NAMES | {
    "w606336": "SegmentUniqueness", "w465178": "eq_geodesic_of_cn",
    "w456832": "piLp_dist_sq", "w016305": "RescaledMetric",
    "w879096": "piLp_geodesic_apply", "w057232": "rescaled_geodesic",
    "w449347": "ProjectionProof", "w329227": "StronglyGeodesicallyConvex",
    "w637689": "le_of_forall_positive_parameters",
    "v962427": "quadratic_growth", "w159613": "hmin",
    "v591684": "near_minimizer_dist_le", "w208520": "exists_minimizer",
    "w358442": "hmDef", "w262948": "hεDef", "w003393": "hεLimit",
    "w613749": "hεAnti", "w494513": "huMem", "w506213": "huBound", "w680367": "huCauchy",
    "v413367": "exists_minimizer_with_growth",
    "w615601": "exists_metricProjection", "w033911": "convexity_of_weighted_squared_dist",
    "w347074": "exists_barycenter", "w831868": "barycenter",
    "w063982": "ProjectionStableFamily", "w441289": "metricProjection_mem",
    "w158376": "metricProjection_spec", "w655158": "dist_metricProjection_le",
    "w481718": "eq_of_dist_sq_nonpos", "w024543": "eq_metricProjection_of_dist_le",
    "w999090": "metricProjection_of_mem", "w260704": "metricProjection_of_subset",
    "w956773": "closedConvex_image", "w179507": "isometry_metricProjection",
    "w878416": "le_of_twice_sq_le", "w576907": "metricProjection_lipschitz",
    "w844384": "exists_limit_of_sq_dist_control", "w080162": "exists_limit_of_bounded_projections",
    "w019087": "tendsto_projection_iInter", "w100737": "closedConvex_closure_iUnion",
    "w240175": "tendsto_projection_closure_iUnion",
    "w469301": "hqMem", "w752278": "hUnion", "w005232": "hClosed",
    "w547868": "Barycenters", "w783880": "variance_inequality",
    "w074484": "barycenter_minimal", "w283922": "eq_barycenter_of_minimal",
    "w273300": "barycenter_mem", "w864220": "isometry_barycenter",
    "w822073": "dist_barycenter_le", "w847686": "barycenter_reindex",
}
# The archive leaves all three PiLp and scaling instances unnamed.
ANONYMOUS = {20: "instHadamardPiLp", 28: "instMetricRescaled", 35: "instHadamardRescaled"}


def normalize(code, module):
    if module == "P.M44549":
        lines = code.splitlines()
        for i, name in ANONYMOUS.items():
            if not lines[i - 1].startswith("instance "):
                raise ValueError(f"Expected an anonymous instance at {module}:{i}")
            lines[i - 1] = lines[i - 1].replace("instance ", f"instance {name} ", 1)
        code = "\n".join(lines)
        code = code.replace("Real.sq_sqrt (by positivity)",
                            "Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)")
    if module == "P.M17783":
        code = code.replace("hK.ne.image", "hK.nonempty.image")
    if module == "P.M89110":
        code = code.replace("h.ne.image", "h.nonempty.image").replace("(h n).ne.mono", "(h n).nonempty.mono")
    return code


def translate(code, module, prefix, names=NAMES):
    # Retain the archive's unconditional choice. Projection.proj has a
    # specified fallback, so the two functions agree only under hypotheses.
    code = re.sub(r"\bproj\b", "metricProjection", code)
    if module == "P.M17783":
        code = code.replace("w615601", "projection_witness").replace("w347074", "barycenter_witness")
    if module == "P.M53316":
        code = code.replace("w449347.w615601", "w449347.projection_witness")
        code = code.replace("w449347.w347074", "w449347.barycenter_witness")
    return rename(code, module, prefix, names)


def block(code, module, prefix, names=NAMES):
    code = stripped(normalize(code, module)).replace("open Filter Topology MeasureTheory", "open Filter Topology")
    return "section\n" + translate(code, module, prefix, names) + "\nend"


def entries(path, code):
    for line, (kind, name) in index(path, code).items():
        if kind == "instance" and name.endswith((".instHadamardPiLp", ".instHadamardRescaled")):
            kind = "theorem instance"
        yield line, kind, name


def source_rows(archive):
    readings = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {(k, n): i for i, k, n in entries(FILE, readings)}
    for module, code in archive.items():
        for line, kind, name in entries(module, normalize(code, module)):
            target = translate(name, module, LIFTS)
            loc = targets.pop((kind, target))
            if module == "P.M44549" and int(line) in ANONYMOUS:
                name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the geodesic means ledger")
    blocks = [source_block(original(directory, m), m) for m in GEODESICS]
    blocks.extend(block(code, m, ISOLATED) for m, code in archive.items())
    return "\n".join(["noncomputable section", *blocks, "end", compare(rows)])


SUITES = {TABLE: comparisons}
