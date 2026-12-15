"""Replay the Gaussian bounds on cuts, with the step-preserving reduction projected."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped

TABLE = "abc-gaussian-cuts"
INTERFACE = {
    "w681057": "TailLipschitz", "w195894": "GaussianStep",
    "w394401": "GaussianCutBound", "w666123": "ReducedCutBound",
}
NAMES = {
    "w357961": "LinearSystems", "w919496": "ValuedLattice",
    "w560912": "LatticeFiltration", "w694147": "CompleteValuedLattice",
    "w228818": "tailProbability", "v008408": "distribution", "v560712": "latticeDistance",
    "w212221": "distribution_Ici", "w178012": "sq_shift_mul_rel_le_dist_sq",
    "w668624": "rel_triangle", "w189959": "distance_eq_sum",
    "v746865": "StepReduction", "w420401": "reduce",
}
READINGS = {
    "w965462": "gaussian_interval_bound", "w033803": "tail_difference_of_le",
    "w628358": "tail_lipschitz", "w057476": "gaussian_step", "w272364": "gaussian_cut_bound",
    "w536628": "reduced_cut_bound", "w181343": "tail_set", "w700477": "ordered",
    "w573381": "hv", "w401429": "hscale", "w107972": "step_value", "w938749": "shift_cost",
    "w838497": "cross_cost",
}


def project(text):
    # Retain the reduction at every step. Neither ranks nor distances are
    # axioms of StepReduction. Its only law makes the reduced steps a filtration.
    return (text.replace("w403962.w683092", "GaussianCuts")
            .replace("A.M.F", "LatticeFiltration A.globalSpace")
            .replace("(A.res P).M.F", "LatticeFiltration (A.space P)"))


def gaussian_cut_comparisons(directory):
    def source(module):
        return original(directory, module)

    module = "P.M72871"
    pairs = checked_pairs(source, TABLE + ".tsv", (module,))
    root = "RationalAbcReading.LocalGeometry"
    prefix = root + ".GaussianCuts."
    pairs = [pair.replace("(`w403962.w683092.", "(`" + prefix) for pair in pairs]
    pairs += [f"(`{prefix}{old}, `{prefix}{new})" for old, new in INTERFACE.items()]
    laws = original(directory, "P.M99433", (99, 115))
    body = stripped(source(module)).replace("open w357961 w919496",
        "open w357961 w919496\n" + project(laws))
    return "\n".join(["noncomputable section", "namespace " + root,
                      "open RationalAbcReading.Preliminary.GaussianHeight (tailProbability)",
                      rename(project(body), NAMES, module), "end " + root, "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: gaussian_cut_comparisons}
