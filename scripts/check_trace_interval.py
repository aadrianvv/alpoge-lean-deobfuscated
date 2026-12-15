"""Replay the interval identification in P.M21307 against the joint trace API."""

from check_abc import CHECK_PAIRS, checked_pairs, declarations, original
from check_local_geometry import rename, stripped
from check_trace_operators import space_names
from check_trace_polynomials import LENGTH_NAMES


def trace_interval(directory):
    module = "P.M21307"

    def source(m):
        return original(directory, m)

    pairs = checked_pairs(source, "abc-trace-interval.tsv", (module,))
    names = space_names(directory) | LENGTH_NAMES | {
        "w383175": "up_map", "w560912": "LatticeFiltration", "w255355": "intervalProjection",
        "v470658": "mapPreserving", "v163401": "restrictInterval", "w134097": "mapBounded",
        "w168669": "length_mono",
    }
    for _, name in declarations(module, source(module)).values():
        names.pop(name.rsplit(".", 1)[-1], None)
    # Keep the original supporting image identity, value bound and concrete
    # trace filtration. Expand the local filtration abbreviation M.F.
    support = original(directory, "P.M24813", (9, 13), (28, 29), (39, 39), (50, 52))
    support += "\nend w961244\n" + original(directory, "P.M24813", (128, 129), (184, 190), (199, 203))

    def replay(text):
        raw = stripped(text).replace("(M.w023390 b a h).F", "(w560912 ((M.w023390 b a h).Sub Unit))")
        raw = raw.replace("M.F", "(w560912 (M.Sub Unit))")
        return rename(raw, names, module)

    pairs = [p.replace("(`w357961.w179441.", "(`RationalAbcReading.LocalGeometry.LinearSystems.Subquotients.")
             for p in pairs]
    return "\n".join(["noncomputable section", "namespace RationalAbcReading.LocalGeometry",
                      "section", replay(support), "end", "section", replay(source(module)), "end",
                      "end RationalAbcReading.LocalGeometry", "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {"abc-trace-interval": trace_interval}
