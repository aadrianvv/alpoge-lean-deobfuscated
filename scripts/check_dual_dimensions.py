"""Compare level reversal, the annihilator counts and the kernel calculation."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename, stripped, validate_model

TABLE = "abc-dual-dimensions"
FILES = {"DualDimensions": "P.M19582", "DualCoefficients": "P.M30009"}
SUPPORT = {
    "w359544": "RationalAbcReading.Elimination", "v598742": "finite_weight_le",
    "w097610": "simplex_count_upper", "w206758": "simplex_count_lower",
    "w412669": "supportedWeightSet_univ",
    "w150186": "translate_add", "w540329": "translate_zero",
    "w267481": "coordWeight_pos", "w300495": "coordWeight_le_one",
    "w563870": "finite_bounded_indices", "w987774": "translate_mem_weightBelow",
    "w516864": "mem_weightBelow_iff", "w723958": "indexWeight_eq_sum",
    "w910113": "mem_weightAtLeast_iff", "w073840": "indexWeight_nonneg",
    "w763942": "indexWeight_add", "w367133": "support_product",
}
NAMES = {
    "w453686": "RationalAbcReading.Elimination.finite_weight_sublevel",
    "w574760": "RationalAbcReading.Elimination.weighted_simplex_lower_bound",
    "v708517": "RationalAbcReading.Elimination.weighted_simplex_upper_bound",
    "v952861": "reverseLevel", "v129398": "reverseLevel_involutive",
    "w509001": "weight_mapDomain", "w291352": "dualWeight_reverseLevel",
    "w597985": "ncard_reversed_weights", "w445663": "finrank_support",
    "w402875": "inf_restrictSupport", "w669417": "finite_strict_indices",
    "w186288": "finrank_inf_add_annihilator", "w492037": "finrank_annihilator_complement",
    "w598755": "finrank_inf_comap", "w073894": "finrank_inf_translate",
    "w037506": "finrank_weightBelow", "w155689": "finrank_truncatedDual",
    "w143246": "finrank_annihilator_translated", "w213596": "finrank_annihilator_below",
    "w250562": "finrank_scaled_lower_bound", "w573381": "hDepth",
    "w062986": "DualConstruction", "v325187": "coeffFunctional", "w431219": "coeffFunctional_apply",
    "w961224": "mem_truncatedAnnihilator", "w003933": "monomial_mem_truncatedSpace",
    "w157630": "expand_dual", "w863590": "annihilator_restrictSupport",
    "w406246": "annihilator_weightBelow", "w792715": "annihilator_weightAtLeast",
    "w475245": "map_annihilator", "w775321": "reversedDegree", "w765952": "degreeWeight",
    "w275957": "indexWeight_eq_degreeWeight", "w861401": "mapDomain_reverse_twice",
    "w823769": "dualWeight_eq_degreeWeight", "w466836": "slotDegree_add",
    "w279171": "slotDegree_zero", "w122871": "slotDegree_single",
    "w873029": "reversedDegree_add", "w560631": "reversedDegree_zero",
    "w578263": "reversedDegree_single", "w963595": "finite_dual_indices",
    "w633240": "finite_dualWeightBelow", "w146108": "finrank_dualWeightBelow",
    "w025986": "ker_of_dual_images", "w112245": "hHigh",
}


def dimension_names(directory):
    return validate_model(directory) | SUPPORT | NAMES


def dimension_comparisons(directory):
    def source(module):
        return original(directory, module)

    modules = tuple(FILES.values())
    pairs = checked_pairs(source, TABLE + ".tsv", modules)
    parts = ["noncomputable section",
             "open RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.WittCoordinates"]
    names = validate_model(directory) | SUPPORT
    for key in ("w357961", "w560388", "w846893"):
        del names[key]
    for module in modules:
        body = rename(stripped(source(module)), names, module)
        # Keep the translation through AlgHom.toLinearMap opaque in the replay.
        if module == "P.M19582":
            body = body.replace("private theorem w073894",
                                "set_option smartUnfolding false in\n"
                                "set_option maxHeartbeats 800000 in\nprivate theorem w073894")
            body = body.replace("exact w598755 (g :=",
                                "exact w598755 (U := truncatedSpace p dep K N) "
                                "(f := (translateWitt dep K y).toLinearMap) (g :=")
        parts.extend(["section", body, "end"])
    parts.extend(["end", CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])
    return "\n".join(parts)


SUITES = {TABLE: dimension_comparisons}
