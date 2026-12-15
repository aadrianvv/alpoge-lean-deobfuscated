"""Replay the standalone rational abc reductions in the archive's notation."""

import re

from check_abc import (
    CHECK_PAIRS, ROOT, abc_certificate, certificate_definitions, checked_pairs, coordinate_definitions, original,
)


GAUSSIAN_MODULES = ("P.M11322", "P.M36161")


def gaussian_comparisons(directory):
    """Replay both modules plus the tail definition and two numerical corollaries."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "gaussian-height.tsv", GAUSSIAN_MODULES)
    prefix = "RationalAbcReading.Preliminary.GaussianHeight"
    pairs.extend([
        f"(`w357961.w228818, `{prefix}.tailProbability)",
        f"(`w403962.w233010.w619976.w361870, `{prefix}.fourthMoment_eq_three)",
        f"(`w403962.w233010.w619976.w394891, `{prefix}.entropy_constant_le)",
    ])
    code = [
        original(directory, "P.M89238", (10, 11), (27, 27)),
        "end w357961", "end",
    ]
    for module in GAUSSIAN_MODULES:
        header, separator, body = source(module).partition("@[expose] public section\n")
        if not separator or not re.fullmatch(r"module\s+public import [\w.]+\s+", header):
            raise SystemExit(f"Unexpected import header in {module}")
        code.extend([body, "end"])
    code.extend([
        original(directory, "P.M61322", (6, 22)),
        "end w403962.w233010.w619976", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(code)


def constraint_comparisons(directory):
    """Replay P.M56484, checking each nominal type before using a common carrier."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "abc-constraints.tsv", ("P.M56484",))
    # The imported expression tree is shared. Check its constructors, lattice
    # notation and the four operations used below against the dependency text.
    for module, first, last, file in (
        ("P.M41727", 13, 16, "LocalEstimate/Constraints"),
        ("P.M41727", 20, 21, "PreliminaryRules"),
        ("P.M41727", 22, 25, "LocalEstimate/PairConstraints"),
        ("P.M41727", 31, 35, "PreliminaryRules"),
        ("P.M52671", 14, 17, "PreliminaryRules"),
    ):
        block = original(directory, module, (first, last))
        block = block.replace("w689164", "LatticeExpression").replace("v783589", "All")
        block = block.replace("v350108", "joinList").replace("w756867", "leafCount")
        text = (ROOT / f"RationalAbc/{file}.lean").read_text(encoding="utf-8")
        if " ".join(block.split()) not in " ".join(text.split()):
            raise ValueError(f"{module}:{first} expression structure or operation differs")

    def lines(first, last):
        return original(directory, "P.M56484", (first, last))

    def common(first, last):
        # Keep the original declaration names. Switch argument and field
        # types only after checking the preceding constructors both ways.
        text = lines(first, last).replace("w689164", "LatticeExpression")
        text = text.replace("w667447 ι V", "Constraint ι V")
        text = text.replace("w793557 ι V", "Factor ι V").replace("v922959 ι V", "Rule ι V")
        text = text.replace(".t ", ".atPoint ").replace(".c ", ".weightCut ")
        return text.replace(".v350108", ".joinList")

    return "\n".join([
        original(directory, "P.M36453", (7, 41), (43, 95), (106, 106)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M71008", (8, 8), (18, 19)),
        "end w357961.w560388",
        "example : @w357961.w560388.w850890 = @RationalAbcReading.LocalEstimate.dimensionGain := rfl",
        "open RationalAbcReading.LocalEstimate (Constraint LatticeExpression)",
        "open RationalAbcReading.Preliminary (Factor Rule RuleSystem leafCount)",
        lines(7, 17).replace("(w689164 w850890)", "(w850890)"),
        """
example (ι V : Type) : w667447 ι V ≃ Constraint ι V where
  toFun
    | .t z T θ => .atPoint z T θ
    | .c ω γ => .weightCut ω γ
  invFun
    | .atPoint z T θ => .t z T θ
    | .weightCut ω γ => .c ω γ
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
""",
        common(18, 40),
        """
example (ι V : Type) : w793557 ι V ≃ Factor ι V where
  toFun a := ⟨a.ϖ, a.g, a.P⟩
  invFun a := ⟨a.ϖ, a.g, a.P⟩
  left_inv _ := rfl
  right_inv _ := rfl
""",
        common(41, 47),
        """
example (ι V : Type) : v922959 ι V ≃ Rule ι V where
  toFun a := ⟨a.z, a.T, a.θ, a.ω, a.γ, a.pl⟩
  invFun a := ⟨a.z, a.T, a.θ, a.ω, a.γ, a.pl⟩
  left_inv _ := rfl
  right_inv _ := rfl
""",
        common(48, 64),
        """
example : w673368 ≃ RuleSystem where
  toFun T := @RationalAbcReading.Preliminary.RuleSystem.mk T.ι T.V T.fin T.dec T.k T.n T.dep T.τ T.o T.small T.rules
  invFun T := @w673368.mk T.ι T.V T.fin T.dec T.k T.n T.dep T.τ T.o T.small T.rules
  left_inv _ := rfl
  right_inv _ := rfl
""",
        # In this final record dotted field notation refers to the shared
        # carriers. Both rule expressions and both constraint tests have
        # their own definition comparisons in the ledger.
        lines(65, 76).replace("T : w673368", "T : RuleSystem")
        .replace("w560388.w779380.w756867", "leafCount").replace(".v783589", ".All")
        .replace("a.v364617", "a.Bounded").replace("a.w231743", "a.Supported"),
        """
example (T : RuleSystem) : w673368.v855993 T ↔ T.WellFormed := by
  constructor
  · exact fun h => ⟨h.card, h.ne, h.dep, h.tau, h.zero, h.size, h.rule⟩
  · exact fun h => ⟨h.card, h.ne, h.dep, h.tau, h.zero, h.size, h.rule⟩
""",
        lines(78, 121),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def stage_predicate_comparisons(directory):
    """Check the concrete predicates at both membership stages in P.M41697."""
    pairs = checked_pairs(
        lambda module: original(directory, module), "abc-stage-predicates.tsv", ("P.M41697",),
        reading_abbrevs={"RationalAbcReading.Certificates.ConstructionFromBalance"},
    )
    return "\n".join([
        original(directory, "P.M82031", (4, 5), (11, 13), (44, 44)),
        coordinate_definitions(directory),
        certificate_definitions(directory),
        # Only the auxiliary polynomial predicate enters the reduction at line 110.
        original(directory, "P.M53904", (14, 17), (56, 59), (72, 72)),
        abc_certificate(directory),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


ENDPOINT_MODULES = (
    "P.M06157", "P.M12122", "P.M58480", "P.M59357",
    "P.M74499", "P.M77181", "P.M86911",
)


def endpoint_comparisons(directory):
    """Replay seven complete cutoff modules and their exact supporting definitions.

    Requires RationalAbc.Cutoff, Harmonic, Parameters, LogGap and Lean.
    The auxiliary ledger covers only the supporting definitions. It adds
    no complete modules to the verification count.
    """
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    source = lambda m: excerpt(m)
    proof_pairs = checked_pairs(source, "abc-endpoints.tsv", ENDPOINT_MODULES)
    support_pairs = checked_pairs(source, "abc-endpoint-definitions.tsv")
    return "\n".join([
        "noncomputable section",
        "namespace w351061",
        excerpt("P.M71087", (9, 12)),                  # radical and natural inequality
        excerpt("P.M26075", (7, 9)),                   # power tower
        "end w351061",
        "namespace w439130.w286904",
        excerpt("P.M82031", (11, 13)),                 # harmonic balance
        "end w439130.w286904",
        "namespace w439130.w846084",
        excerpt("P.M18430", (5, 5)),                   # certificate degree
        "end w439130.w846084",
        "namespace w439130.w564828",
        excerpt("P.M41697", (32, 32), (94, 94), (104, 105)),
        excerpt("P.M09223", (20, 31), (45, 48), (51, 58)),
        "end w439130.w564828",
        # Retain only the exports used by these proofs, from P.M46214
        # and P.M74642. Every exported definition is itself compared.
        "namespace w403962.w233010.w854193",
        "export w439130.w564828 (w391297 w551207 w252312 w100910 depth v776834 v791575 "
        "w179566 w649828 size w710886 w336799 w925924 w771819 w590723 w451474 w925023)",
        "end w403962.w233010.w854193",
        "namespace w403962",
        excerpt("P.M69332", (6, 6)),
        "end w403962",
        "namespace w439130.E.w969710",
        excerpt("P.M54950", (15, 15)),
        "end w439130.E.w969710",
        "namespace w439130.w873140",
        excerpt("P.M67108", (6, 13), (95, 97)),       # height condition
        "open E w969710",
        excerpt("P.M12451", (6, 6), (17, 19), (23, 23)),
        "end w439130.w873140",
        # The seven files have one import each. Keep their complete
        # namespace, section, theorem and proof text after the import.
        *(source(module).split("\n", 1)[1] for module in ENDPOINT_MODULES),
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(support_pairs)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(proof_pairs)),
    ])


PRIME_MODULES = (
    "P.M17207", "P.M20129", "P.M20664", "P.M23878", "P.M70215",
    "P.M66599", "P.M74467", "P.M72296", "P.M83340",
)


def prime_replay(directory):
    """Standalone comparison of complete arithmetic, probability and weight modules."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    # Keep original declarations, including private lemmas. Only the imports,
    # module header, and unused namespace opens are omitted. For each module
    # the source ledger must cover every declaration found by checked_pairs.
    pairs = checked_pairs(lambda m: excerpt(m), "prime-selection.tsv", PRIME_MODULES)
    replay = [
        "import RationalAbc.SelectionErrors",
        "import RationalAbc.PreliminaryBounds",
        "import RationalAbc.PrimeWindow",
        "import RationalAbc.UniformRemainders",
        "import RationalAbc.ExchangeWeights",
        "import RationalAbc.SizeMass",
        "import Lean",
        "noncomputable section",
        excerpt("P.M17207", (3, 26)),
        # Grid recurrence and the scalar part of the stage parameters.
        "namespace w439130.w949381",
        excerpt("P.M35199", (9, 11)),
        "end w439130.w949381",
        excerpt("P.M20129", (5, 34)),
        "namespace w403962.v823908",
        excerpt("P.M09895", (16, 23), (38, 38), (42, 43)),
        "end w403962.v823908",
        "namespace w403962.w895625\nopen v823908",
        excerpt("P.M20664", (7, 79)),
        # The two descriptions of the prime window.
        "section",
        excerpt("P.M23878", (7, 128)),
        "end",
        "namespace w357961.w075803.w700974",
        excerpt("P.M48730", (57, 57)),
        "end w357961.w075803.w700974",
        "namespace w403962",
        excerpt("P.M23956", (54, 55)),
        "end w403962",
        excerpt("P.M70215", (5, 66)),
        # Total variation, the symmetric box law, and the product bounds.
        "section",
        "open MeasureTheory ProbabilityTheory",
        "namespace w357961.w075803",
        excerpt("P.M02194", (14, 15)),
        "end w357961.w075803",
        excerpt("P.M66599", (7, 101)),
        excerpt("P.M60024", (8, 12), (36, 120), (136, 136)),
        "end w357961.w075803",
        excerpt("P.M74467", (7, 275)),
        "end",
        # The exchange argument uses the window, moments, tails and spread.
        "open scoped NNReal BigOperators",
        "namespace w357961.w080701",
        excerpt("P.M68397", (15, 17)),
        "end w357961.w080701",
        excerpt("P.M83340", (10, 156)),
        "namespace w357961.w075803",
        excerpt("P.M68977", (33, 37)),
        "namespace w550942\nopen w080701",
        excerpt("P.M36592", (65, 68)),
        "end w550942\nend w357961.w075803",
        excerpt("P.M72296", (10, 271)),
    ]
    replay.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(replay)


# Each pair runs in a separate Lean process. Only the two modules named
# in the suite count towards its coverage, even when they share definitions.
TRANSFER_GROUPS = {
    "abc-transfer": ("P.M44798", "P.M14996"),
    "abc-transfer-point": ("P.M21381", "P.M65297"),
    "abc-transfer-witt": ("P.M51259", "P.M93719"),
    "abc-transfer-descent": ("P.M69338", "P.M35618"),
    "abc-transfer-inverse": ("P.M05615", "P.M76538"),
}


def transfer_comparisons(directory, suite="abc-transfer"):
    """Compare extended coordinates, input bounds, Witt weights and descent."""
    def source(module):
        return original(directory, module)

    modules = TRANSFER_GROUPS[suite]
    pairs = checked_pairs(source, suite + ".tsv", modules)
    replay = []
    support = []
    # These two batches only need archived theorem types, with the reading
    # proved at each such type. Keep all archived definitions, including
    # the private linear map in P.M05615, with their original bodies.
    headers = suite in ("abc-transfer-descent", "abc-transfer-inverse")
    if headers:
        import csv
        from check_abc import ROOT
        from check_uniform import REUSE_READING, uniform_headers

        with (ROOT / "data" / (suite + ".tsv")).open(encoding="utf-8") as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        replay.extend([REUSE_READING, "set_option smartUnfolding false"])
    if suite in ("abc-transfer", "abc-transfer-point", "abc-transfer-descent"):
        support.extend(checked_pairs(source, "abc-transfer-heights.tsv"))
        replay.extend([
            "noncomputable section",
            "open MvPolynomial",
            "namespace w439130",
            original(directory, "P.M56484", (13, 13), (88, 88)),
            "namespace w949381",
            original(directory, "P.M35199", (15, 24)),
            "end", "end w949381", "end w439130", "end",
        ])
    if suite in ("abc-transfer-descent", "abc-transfer-inverse"):
        support.extend(checked_pairs(source, "abc-transfer-coordinates.tsv"))
        replay.extend([
            "noncomputable section",
            original(directory, "P.M36453", (8, 11), (26, 36), (40, 43), (55, 63), (68, 70)),
            "end maps", "end w357961.w560388.w846893",
            original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
            original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
            "end",
        ])
    # These two shared original files contain only definitions. Rebuild
    # them when required by an importing module, without duplicating credit.
    dependencies = {
        "abc-transfer-point": ("P.M44798",),
        "abc-transfer-descent": ("P.M44798",),
        "abc-transfer-inverse": ("P.M44798", "P.M69338"),
    }
    if suite == "abc-transfer-descent":
        # The type abbreviation in the dehomogenization map is also
        # compared here before use, even though P.M44798 has its own suite.
        variables = ("(`w403962.w089526.w443265, "
                     "`RationalAbcReading.UniformTransfer.ExtendedVariables)")
        if variables not in checked_pairs(source, "abc-transfer.tsv"):
            raise ValueError("Missing extended variables")
        support.append(variables)
    for module in dependencies.get(suite, ()) + modules:
        if headers and module in modules and module != "P.M69338":
            replay.append(uniform_headers(module, source(module), rows))
            continue
        count = 2 if module == "P.M51259" else 1
        text = source(module).split("\n", count)[-1]
        if module == "P.M69338" and suite == "abc-transfer-descent":
            # Share the names of three dependencies of aeval. All three
            # type and value comparisons precede the one for w295700.
            # This avoids reducing the entire substitution homomorphism.
            header = original(directory, module, (82, 85)).strip()
            renamed = header
            for old, new in [
                ("v129527", "RationalAbcReading.WeightedCount.Support.WittCoordinatePolynomial"),
                ("w443265", "RationalAbcReading.UniformTransfer.ExtendedVariables"),
                ("w727109", "RationalAbcReading.UniformTransfer.homogenizingCoordinate"),
            ]:
                renamed = re.sub(rf"\b{old}\b", new, renamed)
            if text.count(header) != 1:
                raise ValueError("Expected the original dehomogenization definition")
            text = text.replace(header, renamed)
        replay.extend([text.replace("open w357961 MvPolynomial", "open MvPolynomial"), "end"])
    check = "set_option smartUnfolding false in\n" + CHECK_PAIRS.lstrip()
    # These closed expressions include many nested Witt vector operations.
    # Go straight to the kernel to avoid retaining the elaborator's reduction cache.
    if headers:
        check = check.replace("    if ← isDefEq a b then return true\n", "")
    replay.append(check.replace("PAIRS", ",\n    ".join(support + pairs)))
    return "\n".join(replay)


METRIC_MODULES = ("P.M44698", "P.M27586", "P.M75696")


def orthogonal_comparisons(directory):
    """Keep all 22 declarations and proofs, sharing the metric and geodesic API."""
    modules = ("P.M16536", "P.M67763", "P.M39748")
    pairs = checked_pairs(lambda module: original(directory, module), "abc-orthogonal.tsv", modules)
    # P.M28661 supplies the common notion of a cone. Check every field
    # before using one type for membership proofs in the product argument.
    shape = original(directory, "P.M28661", (20, 23)).replace("w848504", "BoxCone").replace("𝒦", "K")
    shape = shape.replace("(c : ℝ≥0)", "c : ℝ≥0")
    if shape.strip() not in (ROOT / "RationalAbc/Lifts/OrthogonalCones.lean").read_text(encoding="utf-8"):
        raise ValueError("Different cone fields in P.M28661")
    # Every use of geodesic composition has the first endpoint at time zero.
    # The remaining aliases bind imported notation to the shared API.
    prelude = """
open RationalAbcReading.Lifts RationalAbcReading.Lifts.HadamardSpace RationalAbcReading.Lifts.MetricCone
open Set
open scoped NNReal
noncomputable section
section
variable {X : Type*} [MetricSpace X] [HadamardSpace X]
theorem w325004 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
theorem w643257 (x y : X) : geodesic x y 0 = x :=
  (eq_geodesic_of_dist_le (by simp) (by simp) (by simp)).symm
theorem w832102 (x y : X) {s t : ℝ} (_ : (0 : ℝ) ∈ Icc 0 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    geodesic (geodesic x y 0) (geodesic x y s) t = geodesic x y ((1 - t) * 0 + t * s) := by
  rw [w643257, mul_zero, zero_add, geodesic_initial x y hs ht]
theorem w283495 (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from cn_inequality x y z w325004]
end
"""
    aliases = {
        "w281695": "geodesic", "w525881": "dist_geodesic_left", "w038080": "dist_geodesic_right",
        "w773463": "cn_inequality", "w286529": "geodesic_reverse", "w039291": "mid_comm",
        "w626702": "eq_geodesic_of_dist_le", "w232291": "dist_geodesic_le", "w275544": "mid_eq_half_smul_box",
        "w225675": "coneNorm", "w530770": "coneInner", "w889675": "coneNorm_smul",
        "w659468": "coneInner_smul_right", "w909958": "coneNorm_box_sq", "v758105": "dist_sq_eq",
        "v039638": "MetricCone.dist_smul", "w661912": "box_comm", "w933315": "dist_box_le",
        "w828581": "coneInner_add_le_box", "w044525": "coneInner_comm", "w206583": "coneInner_self",
        "w603083": "coneNorm_nonneg", "w966426": "eq_box_of_coneNorm_le_of_coneInner", "w848504": "BoxCone",
    }

    def replay(module, start, stop):
        text = original(directory, module, (start, stop))
        text = text.replace("[v767560 ", "[HadamardSpace ").replace("[w903466 ", "[MetricCone ")
        return re.sub(r"\b\w+\b", lambda m: aliases.get(m[0], m[0]), text)

    return "\n".join([
        prelude, replay("P.M16536", 8, 85), "open w357961.v767560.w372068",
        "namespace w357961.w903466", replay("P.M67763", 13, 13), replay("P.M67763", 16, 30),
        "end w357961.w903466", "open w357961.w903466",
        "namespace w357961.w080701.w839857", replay("P.M39748", 13, 118),
        "end w357961.w080701.w839857",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def opposite_comparisons(directory):
    """Replay all proofs in P.M19375 with the shared metric-cone operations."""
    pairs = checked_pairs(lambda module: original(directory, module), "abc-opposite.tsv", ("P.M19375",))
    aliases = {
        "w225675": "coneNorm", "w530770": "coneInner", "w809199": "dist_self_box",
        "w909958": "coneNorm_box_sq", "w986523": "coneNorm_zero", "w603083": "coneNorm_nonneg",
        "v758105": "dist_sq_eq", "w658576": "smul_box", "v171606": "MetricCone.smul_zero",
        "w828581": "coneInner_add_le_box", "w206583": "coneInner_self", "w126598": "coneInner_smul_left",
        "w659468": "coneInner_smul_right", "w044525": "coneInner_comm", "w661912": "box_comm",
        "w966426": "eq_box_of_coneNorm_le_of_coneInner", "w224828": "box_smul_add",
        "w087532": "coneInner_zero_right", "w918220": "geodesic_eq_box",
    }

    def common(text):
        # Dot notation on the local orthogonality predicate uses the same
        # numbers as two global inequalities. Preserve those member names.
        text = text.replace("w903466.w828581", "coneInner_add_le_box").replace("w903466.w933315", "dist_box_le")
        text = text.replace("v767560.w248633", "ClosedConvex").replace("v767560.w258758", "GeodesicallyConvex")
        return re.sub(r"(?<!\.)\b\w+\b", lambda m: aliases.get(m[0], m[0]), text)

    # Give the reading versions the archive's precise section telescope.
    # Three results need no Hadamard space. The other two introduce that
    # instance after the points. Each wrapper applies its named theorem.
    adapted = {
        "IsConeOrthogonal.symm": "(h : IsConeOrthogonal n n' z) : IsConeOrthogonal n' n z := IsConeOrthogonal.symm h",
        "orthogonal_zero": "(n n' : X) : IsConeOrthogonal n n' 0 := orthogonal_zero n n'",
        "isClosed_orthogonal": "(n n' : X) : IsClosed {z | IsConeOrthogonal n n' z} := isClosed_orthogonal n n'",
        "IsConeOrthogonal.smul_right": "(h : IsConeOrthogonal n n' z) (a : ℝ≥0) : IsConeOrthogonal n n' (a • z) := IsConeOrthogonal.smul_right h a",
        "IsConeOrthogonal.smul_left": "(h : IsConeOrthogonal n n' z) (a : ℝ≥0) : IsConeOrthogonal (a • n) (a • n') z := IsConeOrthogonal.smul_left h a",
    }
    wrappers = []
    for i, (name, proof) in enumerate(adapted.items()):
        target = "`RationalAbcReading.Lifts.MetricCone." + name + ")"
        if sum(pair.endswith(target) for pair in pairs) != 1:
            raise ValueError(f"Missing or ambiguous opposite point comparison for {name}")
        pairs = [pair.replace(target, f"`compareOpposite{i})") for pair in pairs]
        wrappers.append(f"theorem compareOpposite{i} {proof}")

    return "\n".join([
        """
open RationalAbcReading.Lifts RationalAbcReading.Lifts.HadamardSpace RationalAbcReading.Lifts.MetricCone
open scoped NNReal
noncomputable section
attribute [local simp] coneInner_zero_right coneInner_zero_left
namespace w357961.w903466
variable {X : Type*} [MetricSpace X] [MetricCone X]
""",
        common(original(directory, "P.M70436", (30, 30))),
        common(original(directory, "P.M10674", (25, 25), (41, 41))),
        "variable [HadamardSpace X] {n n' x y z : X}",
        common(original(directory, "P.M10674", (82, 84))),
        common(original(directory, "P.M19375", (15, 121))),
        "end w357961.w903466",
        "variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X] {n n' z : X}",
        *wrappers,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def score_comparisons(directory):
    """Compare all thirteen projective score definitions, including their bodies."""
    pairs = checked_pairs(lambda module: original(directory, module), "abc-projective-score.tsv", ("P.M64412",))
    return "\n".join([
        "open Polynomial", "open scoped NNReal",
        original(directory, "P.M64412", (9, 41)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def score_bound_comparisons(directory):
    """Replay all 21 theorems against the original score definitions."""
    def index_source(module):
        # The first four theorems carry an inline attribute. Strip it
        # only for indexing, with line numbers and proof text unchanged.
        return original(directory, module).replace("@[simp] theorem ", "theorem ")

    pairs = checked_pairs(index_source, "abc-score-bounds.tsv", ("P.M64846",))
    return "\n".join([
        "open Polynomial", "open scoped NNReal",
        original(directory, "P.M64412", (9, 41)),
        original(directory, "P.M64846", (7, 155)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def score_basis_source(directory):
    return "\n".join([
        "open Polynomial", "open scoped NNReal",
        original(directory, "P.M64412", (9, 41)),
        # Fix the polynomial coefficient field before Lean looks for its Bézout instance.
        original(directory, "P.M80790", (8, 226)).replace(
            "irreducible_X.coprime_iff_not_dvd", "(irreducible_X (R := k)).coprime_iff_not_dvd"),
        original(directory, "P.M15191", (8, 188)),
        "attribute [local instance] EuclideanDomain.gcdMonoid",
        original(directory, "P.M21141", (8, 122)),
        original(directory, "P.M01257", (10, 84)),
    ])


def score_basis_comparisons(directory):
    """Replay the local order, interpolation and optimality proofs."""
    modules = ("P.M80790", "P.M15191", "P.M21141", "P.M01257")
    pairs = checked_pairs(lambda module: original(directory, module), "abc-score-basis.tsv", modules)
    # The source record is a proposition. Check both constructor maps
    # before identifying just that carrier in the elaborated types.
    # None of the eight definitions in the ledger uses the record.
    bridge = """
section
variable {k : Type} [Field k] {ι : Type}
example (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) :
    w357961.w080701.w874080.w380327 m N b l D x y ↔
      RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Interpolates m N b l D x y := by
  constructor
  · intro h
    exact ⟨h.w287158, h.w738747, h.w684590⟩
  · intro h
    exact ⟨h.left_degree, h.right_degree, h.vanishes⟩
end
"""
    align = """    let sourceType := source.type.replace fun
      | .const n us => if n == `w357961.w080701.w874080.w380327 then
        some (.const `RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Interpolates us) else none
      | _ => none
    unless ← same sourceType ty do"""
    check = CHECK_PAIRS.replace("    unless ← same source.type ty do", align)
    if check == CHECK_PAIRS:
        raise ValueError("Missing score-basis type comparison")
    return "\n".join([
        score_basis_source(directory),
        bridge, check.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def score_limit_source(directory):
    return "\n".join([
        score_basis_source(directory),
        original(directory, "P.M60514", (9, 207)),
        original(directory, "P.M54024", (7, 180)),
        original(directory, "P.M34018", (10, 107)),
    ])


def score_limit_comparisons(directory):
    """Replay all three arbitrary-weight modules."""
    modules = ("P.M60514", "P.M54024", "P.M34018")
    pairs = checked_pairs(lambda module: original(directory, module), "abc-score-limit.tsv", modules)
    return "\n".join([
        score_limit_source(directory),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def three_node_comparisons(directory):
    """Replay all three modules and test the active response law."""
    modules = ("P.M65112", "P.M90542", "P.M21198")
    pairs = checked_pairs(lambda module: original(directory, module), "abc-three-node.tsv", modules)
    # Apply the reading directly at the original constant-weight choices.
    active = original(directory, "P.M06269", (21, 22)).strip()
    if not active.startswith("theorem w864151 ") or not active.endswith(" := by"):
        raise ValueError("Unexpected active response statement")
    return "\n".join([
        score_limit_source(directory),
        original(directory, "P.M64846", (7, 155)),
        original(directory, "P.M65112", (7, 99)),
        original(directory, "P.M90542", (7, 157)),
        original(directory, "P.M21198", (9, 172)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
        original(directory, "P.M06269", (12, 12), (15, 15), (20, 20)),
        active.replace("theorem w864151", "example").removesuffix(" by") +
        " (RationalAbcReading.Preliminary.Exchange.ProjectiveScore.response N).active ω h₁ h₂",
        "end w357961.w080701",
    ])


def metric_comparisons(directory):
    """Bind the existing metric proof replay to the three whole-module ledgers."""
    from check_abc import metric_lifts_comparisons

    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "metric-lifts.tsv", METRIC_MODULES)
    replay = metric_lifts_comparisons(directory)
    pairs.remove("(`w357961.v767560, `RationalAbcReading.Lifts.HadamardSpace)")
    # The existing comparator constructs the midpoint class in each direction.
    # It keeps the other declarations under one isolated replay namespace.
    if "theorem sameHadamard" not in replay:
        raise ValueError("Missing Hadamard space comparison")
    for pair in pairs:
        for scope in ("w357961.v767560.w372068.", "w439130.E.w969710."):
            pair = pair.replace("(`" + scope, "(`RationalAbcReading.Lifts.MetricArchive.")
        if replay.count(pair) != 1:
            raise ValueError(f"Expected the metric comparison {pair}")
    return replay


def coordinate_comparisons(directory):
    """Replay every named P.M36453 declaration and compare both anonymous instances."""
    module = "P.M36453"
    source = original(directory, module)
    pairs = checked_pairs(lambda _: source, "abc-coordinates.tsv", (module,))
    namespace = "w357961.w560388.w846893"
    if not source.startswith("module\npublic import Mathlib\npublic import Q.M97701\n\n@[expose] public section\n\n"):
        raise ValueError("Unexpected P.M36453 prelude")
    # Seven definitions move Fact p.Prime or the slot type ι
    # in the binder list. Reapply the reading definitions in the archived
    # context and compare both type and value with the original constants.
    arguments = {
        65: ("Auxiliary.mapFamily", "f z"),
        73: ("Auxiliary.expandAtSum", "p dep K"),
        77: ("Auxiliary.wittDerivative", "p K I"),
        81: ("LocalEstimate.translateWitt", "dep K y"),
        85: ("LocalEstimate.translatedWeightAbove", "dep K y ω θ"),
        89: ("WeightedPoint.integerWittPoint", "p K y"),
        91: ("Elimination.frobeniusFamily", "i z"),
    }
    lines = source.splitlines()
    for line, (reading, args) in arguments.items():
        header = lines[line - 1].partition(" :=")[0]
        name = header.split()[1]
        row = f"(`{namespace}.{name}, `RationalAbcReading.{reading})"
        pairs[pairs.index(row)] = f"(`{namespace}.{name}, `{namespace}.replay{line})"
        adapter = header.replace(f" {name} ", f" replay{line} ", 1)
        if lines[line - 2].startswith("variable "):
            adapter = lines[line - 2] + "\n" + adapter
        end = line if lines[line - 1].endswith(" :=") else line - 1
        lines[end] += "\n" + adapter + f" := RationalAbcReading.{reading} {args}"

    instances = """
open w357961.w560388.w846893 RationalAbcReading.WeightedCount.Support in
example {ι : Type} [DecidableEq ι] (dep : ι → ℕ) :
    (inferInstance : DecidableEq (v973332 dep)) = (inferInstance : DecidableEq (WittCoordIdx dep)) := rfl
open w357961.w560388.w846893 RationalAbcReading.WeightedCount.Support in
example {ι : Type} [Finite ι] (dep : ι → ℕ) :
    (inferInstance : Fintype (v973332 dep)) = (inferInstance : Fintype (WittCoordIdx dep)) := rfl
"""
    return "\n".join(lines[6:] + ["end", instances, CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs))])


SUITES = {
    "abc-coordinates": coordinate_comparisons,
    "prime-selection": prime_replay,
    "abc-constraints": constraint_comparisons,
    "abc-stage-predicates": stage_predicate_comparisons,
    "abc-endpoints": endpoint_comparisons,
    "gaussian-height": gaussian_comparisons,
    **{name: (lambda directory, suite=name: transfer_comparisons(directory, suite))
       for name in TRANSFER_GROUPS},
    "metric-lifts": metric_comparisons,
    "abc-orthogonal": orthogonal_comparisons,
    "abc-opposite": opposite_comparisons,
    "abc-projective-score": score_comparisons,
    "abc-score-bounds": score_bound_comparisons,
    "abc-score-basis": score_basis_comparisons,
    "abc-score-limit": score_limit_comparisons,
    "abc-three-node": three_node_comparisons,
}
