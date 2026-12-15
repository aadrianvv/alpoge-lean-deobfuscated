"""Descending an endomorphism to a subquotient in the common measured model."""

from check_abc import ROOT, CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model
from check_relative import support


SPACE_SUPPORT = (
    ("P.M87874", ((10, 14), (22, 27), (66, 66), (93, 93)), ""),
    ("P.M31633", ((10, 13), (40, 41), (46, 48), (54, 69), (76, 77), (80, 81),
                  (115, 122), (128, 134)), ""),
    ("P.M29268", ((7, 13), (40, 79)), "end w357961.w179441"),
    ("P.M24813", ((9, 13), (28, 49), (56, 60), (128, 129), (167, 167),
                  (174, 179), (191, 194), (201, 203)), ""),
    ("P.M21307", ((9, 26), (34, 35), (70, 70)), "end w357961.w179441"),
    ("P.M53795", ((11, 18), (59, 60), (63, 65), (92, 92)), "end w322504\nend w357961"),
)
SPACE_NAMES = {
    "w179441": "Subquotients", "w900477": "rowProduct_mono", "w219884": "selectionMatrix_mul_symm",
    "w174755": "comap_reindex_symm", "w198527": "comap_reindex_le_iff", "w876644": "reindex",
    "w484325": "mem_reindex", "w618945": "mem_reindex_symm", "w744000": "mem_up",
    "w699019": "up_pow", "w139986": "embed_trace_up", "w404257": "measured_subquotient",
    "w888858": "complete_subquotient", "v163401": "traceSubspace", "w425326": "rel_lift",
    "v391976": "lift_le_iff", "v503235": "lift_injective", "v451103": "lift_inf", "v496914": "lift_sup",
    "v377980": "lift_top", "v693254": "lift_bot", "w245937": "lift_traceSubspace",
    "w921348": "traceSubspace_mono", "w262762": "length_eq_rel_lift",
    "w023390": "subquotient", "w991543": "traceTo", "w684419": "lift_traceTo",
    "w706484": "traceTo_top", "w077949": "Trace", "v834982": "liftFromQuotient",
    "w104503": "up_liftFromQuotient", "w015933": "liftFromQuotient_le_iff",
    "w000457": "liftFromQuotient_injective", "w645085": "liftFromQuotient_traceTo",
    "w605476": "mem_liftFromQuotient", "w122591": "traceTo_le_iff",
}
REP_NAMES = {"w219305": "Representatives", "w075339": "mk_mem_iff", "v153612": "exists_representatives"}
ACTION_NAMES = {
    "w935690": "SubquotientAction", "w619244": "exists_graph_modulo", "w187899": "descend_matrix",
    "v500975": "quotientClass", "w683991": "quotientClass_eq_zero", "w310028": "mem_traceTo_iff",
    "w490794": "Induces", "w639715": "exists_induced", "w666769": "ext_on_classes",
    "w359534": "induces_scalar", "v633342": "unique", "w700764": "mapEnd_traceTo",
    "v217028": "eq_zero_iff", "w296595": "hImage",
}


def space_names(directory):
    names = validate_model(directory) | SPACE_NAMES
    path = ROOT / "RationalAbc/LocalEstimate/TraceSpace.lean"
    if not path.read_text(encoding="utf-8").endswith(support(directory, names, SPACE_SUPPORT)):
        raise ValueError("Check the subquotient and trace dependencies")
    return names


def trace_operators(directory):
    def source(module):
        return original(directory, module)

    reps, action = "P.M35010", "P.M10939"
    pairs = checked_pairs(source, "abc-trace-operators.tsv", (reps, action))
    names = space_names(directory)
    # The last variable and include commands in P.M35010 follow its two
    # declarations and govern no statement. Close the two namespaces there.
    first = original(directory, reps, (9, 30)) + "\nend w219305\nend w357961"
    parts = ["noncomputable section", "namespace RationalAbcReading.LocalGeometry",
             rename(stripped(first), names, reps), rename(stripped(source(action)), names, action),
             "end RationalAbcReading.LocalGeometry", "end"]
    pairs = [pair.replace("(`w357961.w560388.w779380.", "(`RationalAbcReading.LocalGeometry."
                          "LinearSystems.Coordinates.GaussianGrid.")
             .replace("(`w357961.", "(`RationalAbcReading.LocalGeometry.LinearSystems.")
             for pair in pairs]
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


SUITES = {"abc-trace-operators": trace_operators}
