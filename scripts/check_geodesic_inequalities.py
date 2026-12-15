"""Compare all 50 geodesic and closure theorems, including the Hilbert space instance."""

import csv
import re

from check_abc import ROOT, original
from check_cone_definitions import LIFTS, NAMES as CONE_NAMES
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import stripped

TABLE = "abc-geodesic-inequalities"
FILES = ("MetricCone", "ConvexBalls", "FlatTriangle", "Projection", "GeodesicInequalities")
MODULES = ("P.M77540", "P.M08623", "P.M03765")
ORDER = ("P.M44698", "P.M27586", "P.M08252", "P.M77540", "P.M08623", "P.M16536", "P.M03765")
INTERNAL = ("P.M77540", "P.M08623", "P.M16536")
NAMES = CONE_NAMES | {
    "w037192": "SatisfiesCN", "w558385": "geodesic_satisfies_cn",
    "w325004": "half_mem_unit_interval", "w108909": "dist_on_segment",
    "w643257": "geodesic_zero", "w286529": "geodesic_flip",
    "w005155": "convex_combination_mem_unit_interval", "w832102": "geodesic_subsegment",
    "w295421": "dist_le_of_common_start", "w124297": "weighted_four_point_bound",
    "w287078": "closure_convex", "w716778": "hadamardSpace_subtype",
    "w222485": "cauchySeq_of_convergent_endpoints", "v970510": "CNEquality",
    "v558824": "extend_right", "v041209": "rotate_mid", "v670033": "rotate",
    "w566459": "half_interior", "w364845": "hThird", "w502249": "hRatio",
    "w621878": "hSubsegment", "w631905": "hTriangle",
    "w232291": "dist_geodesic_le", "w098123": "reshetnyak_inequality",
    "w649846": "lipschitz_map_geodesic", "w525881": "dist_geodesic_left",
    "w038080": "dist_geodesic_right", "w626702": "eq_geodesic_of_dist_le",
    "w039291": "mid_comm", "w283495": "cn_mid", "w056797": "tendsto_geodesic",
    "w282220": "quadrilateral_inequality", "w715077": "flat_triangle_dist_sq",
    "w318740": "isometry_map_geodesic", "w773943": "isometric_smul_geodesic",
    "v911682": "closure", "v189769": "iInter", "v003453": "inter", "v003294": "univ",
    "w894486": "geodesicallyConvex_equalizer", "w633440": "closedConvex_range",
    "v257266": "hadamardSpace", "w257364": "coe_geodesic",
    "w878157": "of_dense_midpoints", "w473689": "of_innerProductSpace",
}
# The implementation and public wrappers use the same short names in two scopes.
PROOFS = {
    "w232291": "convex_distance", "w098123": "reshetnyak_by_optimization",
    "w649846": "map_segment_of_preserved_distance", "w525881": "dist_from_start",
    "w038080": "dist_to_end", "w626702": "unique_of_endpoint_bounds",
    "w039291": "mid_symmetric", "w283495": "midpoint_bound",
    "w056797": "continuous_interpolation", "w282220": "quadrilateral_bound",
    "w715077": "dist_sq_of_cn_equality", "w633440": "range_is_closed_convex",
    "w878157": "hadamard_of_dense_cn", "w473689": "hilbert_midpoints",
}


def rename(code, module, prefix, names=NAMES):
    if module == "P.M03765":
        for key, value in PROOFS.items():
            code = code.replace("w372068." + key, "w372068." + value)
    names = names | {"w357961": prefix} | (PROOFS if module in INTERNAL else {})
    return re.sub(r"\b[wv][0-9]{6}\b", lambda match: names[match[0]], code)


def source_block(code, module, names=NAMES):
    code = stripped(code).replace("open Filter Topology MeasureTheory", "open Filter Topology")
    code = code.replace("  ne : K.Nonempty", "  nonempty : K.Nonempty")
    code = code.replace("Set.mem_setOf_eq", "Set.mem_ofPred_eq")
    code = code.replace("hf.lipschitz (hf.dist_eq", "hf.lipschitzWith (hf.dist_eq")
    return "section\n" + rename(code, module, ISOLATED, names) + "\nend"


def entries(path, text):
    for line, (kind, name) in index(path, text).items():
        if kind == "instance" and name.endswith((".w473689", ".of_innerProductSpace")):
            kind = "theorem instance"
        yield line, kind, name


def source_rows(archive):
    targets = {}
    for file in FILES:
        path = f"RationalAbc/Lifts/{file}.lean"
        for line, kind, name in entries(path, (ROOT / path).read_text(encoding="utf-8")):
            targets[kind, name] = path, line
    for module in MODULES:
        for line, kind, name in entries(module, archive[module]):
            target = rename(name, module, LIFTS)
            file, loc = targets.pop((kind, target))
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=file,
                       reading_line=loc)


def compare(rows):
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    proved = ", ".join("`" + r["reading_name"] for r in rows if r["kind"] == "theorem instance")
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    check = TRANSPORT.replace(READING, LIFTS).replace("NAMES", targets)
    return check.replace("THEOREM_INSTANCES", proved).replace("EXPECTED_VALUES", str(values))


def comparisons(directory):
    archive = {m: original(directory, m) for m in ORDER}
    rows = list(source_rows(archive))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the geodesic inequality ledger")
    blocks = [source_block(code, m) for m, code in archive.items()]
    return "\n".join(["noncomputable section", *blocks, "end", compare(rows)])


SUITES = {TABLE: comparisons}
