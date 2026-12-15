"""Pass a single finite tolerance to all cell grids in P.M75652."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_grid_blocks import block_names
from check_local_geometry import rename, stripped


def scale_names(directory):
    names = block_names(directory)
    names.update({
        "w885466": "RationalAbcReading.LocalEstimate.exists_box_with_small_growth",
        "w373745": "growth",
        # The field here belongs to FiniteGridLift, not CoefficientModel.
        "w582376": "respects_grid",
    })
    return names


def at_slot_depth(text):
    # The count in BoxGrowth uses definitionally equal names for the
    # index and the degree. State the type at the local model before rw.
    return text.replace(" hη\n  rw [←", """ hη
  change ({I : Coordinates.WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, Coordinates.WittCoordinates.slotDegree p I β ≤ s β + c * p ^ j β}.ncard : ℝ) ≤
    (1 + η) * {I : Coordinates.WittCoordinates.WittMultiIndex (slotDepth j) |
      ∀ β, Coordinates.WittCoordinates.slotDegree p I β ≤ s β}.ncard at growth
  rw [←""")


def scale_comparisons(directory):
    module = "P.M75652"

    def source(name):
        return original(directory, name)

    pairs = checked_pairs(source, "abc-uniform-grid.tsv", (module,))
    pairs = [pair.replace("(`w439130.w873140.", "(`RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates.")
             for pair in pairs]
    text = at_slot_depth(rename(stripped(source(module)), scale_names(directory), module))
    return "\n".join(["noncomputable section", "namespace RationalAbcReading.LocalGeometry", text,
                      "end RationalAbcReading.LocalGeometry", "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {"abc-uniform-grid": scale_comparisons}
