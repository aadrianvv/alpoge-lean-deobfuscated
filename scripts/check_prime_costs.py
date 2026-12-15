"""Compare the finite sums in P.M22911 and P.M87996 over projected place data."""

from check_abc import CHECK_PAIRS, checked_pairs, original
from check_local_geometry import rename

TABLE = "abc-prime-costs"
MODULES = ("P.M22911", "P.M87996")
NAMES = {
    "v928440": "primeSupport", "w996999": "cost",
    "w945147": "totalDefect", "w546755": "CostBound", "w293329": "CostTriangle",
    "w653858": "potential", "w695190": "awayDefect", "w919065": "PotentialLattice",
    "w184243": "IntegerCosts", "w892853": "log_factorization", "w582265": "weighted_sum_mono",
    "w696349": "scaled_exponent_nonneg", "w574378": "cost_bound", "w210938": "cost_triangle",
    "w634788": "sum_le_away", "w166451": "notMem_support", "w780119": "cost_error_le_sum",
    "w082030": "potential_lattice", "w738696": "integer_costs",
}
PROVIDERS = {
    "v746865": "Places", "v622112": "Degree", "v968609": "regular", "w640768": "defect",
    "w689796": "height", "w919496": "ValuedLattice", "w070701": "V",
    "w795580": "degree_bound", "w850072": "nonnegative", "w821279": "disjoint",
    "w534591": "hprime", "v281426": "degree_bound",
}


def project(text):
    # Project exactly the single-place laws consumed in the two modules.
    text = (text.replace("A.M.Sub Unit", "A.space").replace("A.X q", "A.point q")
            .replace("w683092.", "").replace("w927660.w903618 ℓ", "A.localCost ℓ")
            .replace("w927660.w904228 ℓ", "A.scaled_le ℓ").replace("w927660.w293169 ℓ", "A.triangle ℓ")
            .replace("w927660.w249673 d", "d.summable").replace("v746865.w746029 q d", "d.height_bound q")
            .replace("w927660.w534037 ℓ d", "d.cost_lower ℓ")
            .replace("w927660.w102578 ℓ d", "d.cost_sup ℓ").replace("w927660.w003474 ℓ d", "d.cost_inf ℓ"))
    # The projected degree inequality already has card Unit = 1.
    text = text.replace("  simp only [Fintype.card_unit, Nat.cast_one] at w795580\n", "")
    # Its shifted-index input is stated after applying ENNReal.toReal_mono.
    if "ENNReal.toReal_mono (w927660.w479343" in text:
        text = (text.replace("w696349 hφ ℓ", "w696349 (m := m) hφ ℓ")
                .replace("φ * _ ≤ φ' * _", "φ * m.factorization ℓ ≤ φ' * m.factorization ℓ"))
        start = text.index("      ENNReal.toReal_mono (w927660.w479343")
        end = text.index("  · have hs :=", start)
        text = text[:start] + "      A.mono ℓ w850072 hle' U U'\n" + text[end:]
    return rename(text.replace("private theorem", "theorem"), PROVIDERS, "P.M87996")


def support(source):
    def read(module, *ranges):
        rows = source(module).splitlines()
        return "\n".join("\n".join(rows[a-1:b]) for a, b in ranges)
    return project("\n".join([
        read("P.M95573", (58, 58)), read("P.M99433", (24, 28), (45, 50)),
        "section", "variable {A : Places} (d : Degree A)", read("P.M12104", (18, 19)), "end",
        read("P.M12104", (24, 25), (68, 72), (86, 100)),
    ]))


def body(source, module):
    lines = source(module).splitlines()
    return project("\n".join(lines[11 if module == "P.M22911" else 14:-1]))


def prime_costs_comparisons(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, TABLE + ".tsv", MODULES)
    root = "RationalAbcReading.LocalGeometry.PrimeCosts"
    for old in ("w403962.w683092", "w403962.w620020"):
        pairs = [p.replace("(`" + old + ".", "(`" + root + ".") for p in pairs]
    pairs += [f"(`{root}.{old}, `{root}.{NAMES[old]})" for old in (
        "v928440", "w996999", "w945147", "w546755", "w293329", "w653858", "w695190",
        "w919065", "w184243",
    )]
    return "\n".join(["noncomputable section", "open scoped NNReal ENNReal BigOperators",
                      "namespace " + root, "open LinearSystems LinearSystems.ValuedLattice",
                      support(source), *(body(source, m) for m in MODULES), "end " + root, "end",
                      CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {TABLE: prime_costs_comparisons}
