"""Compare the complete last length argument with explicit sampling witnesses."""

import csv
import re

from check_abc import ROOT, declarations, original
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import stripped, validate_model
from check_scale_comparison import NAMES as SCALE_NAMES

TABLE = "abc-combine-bounds"
FILES = {"P.M77216": "CombineLocalBounds"}
NAMES = SCALE_NAMES | {
    "v364617": "boundedBy", "v394629": "boxParameters", "v803917": "eval_map", "w000881": "eval_eq",
    "w001928": "hSigmaBound", "w032394": "hError", "w081014": "combineLocalBounds", "w083735": "hleDepth",
    "w119621": "transfer", "w139220": "mapped_word_admissible", "w161285": "N_pos", "w172889": "hheight",
    "w187632": "hnaThree", "w188036": "pointPolynomial", "w203289": "hFOne", "w213154": "thresholdJoin",
    "w228570": "hasCoordinate", "w238992": "hESq", "w239323": "hA", "w280850": "hp125",
    "w300223": "perturbAtom", "w306891": "hESixteen", "w315453": "map_threshold_join",
    "w337679": "LocalComparisonInput", "w344028": "constraint_le_weightBelow",
    "w351557": "eventuallyApprox", "w352303": "hRadius", "w354342": "hexp", "w364621": "cost",
    "w370334": "hE4", "w376082": "openWeight_mono", "w397722": "hScaled", "w399736": "hΔ",
    "w405995": "uniform", "w417832": "evaluation_mod_prime_power", "w418352": "hNpos", "w441559": "heSq",
    "w451021": "polynomialConstraint", "w469651": "hCutoff", "w480998": "ev_congr", "w489760": "hbOne",
    "w503267": "hFive", "w516864": "mem_weightBelow_iff", "w578897": "hkOne",
    "w592518": "vanishing_antitone", "w606670": "RationalAbcReading.Auxiliary.mem_weightAtMost_iff",
    "w639603": "hSquare", "w653367": "hFsmall", "w657095": "hLarge",
    "w671823": "word_value_eq_level_eval", "w713276": "hne", "w731238": "Words", "w732630": "hσpos",
    "w743421": "hProduct", "w748464": "hE_inv", "w749115": "hmass", "w773225": "ha3",
    "w816255": "closedWeight_le_open", "w879222": "logRadius", "w885786": "auxiliaryHeight",
    "w908112": "heQuarter", "w911751": "hσFive", "w924906": "hbCube", "w935253": "leafCount_map",
    "w979088": "eval_substitute",
}


def translate(text, names):
    text = text.replace("tow207321", "toGaussianModel").replace("G.", "ResidueEvaluation.")
    return re.sub(r"\b[wvo]\d{6}\b", lambda m: names[m[0]], text)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r} in P.M77216")
    return text.replace(old, new)


def replay(archive, names):
    source = stripped(archive["P.M77216"])
    # Directly open the shared coordinates rather than the source's explicit
    # lists, which contain identifiers supplied by the reading adapters.
    opening = f"""open {READING}.LinearSystems {READING}.LinearSystems.Coordinates
open {READING}.LinearSystems.Coordinates.WittCoordinates {READING}.LinearSystems.ResidueGeometry
open {READING}.PrimeGeometry.Estimates
"""
    i = source.index("open w357961")
    j = source.index("section Spaces", i)
    source = source[:i] + opening + source[j:]
    # The local extension argument shares a source name with a structure projection.
    source = replace_once(source, "scale w281695 w582376", "scale extend approximate")
    source = replace_once(source, "w281695 p W", "extend p W")
    source = replace_once(source, "w582376 p (v973332", "approximate p (v973332")
    # The common interface supplies the same two consequences for a single
    # model, with the eventual approximation requiring p ≠ 2 as in the proof.
    source = replace_once(source, """  obtain ⟨w283160⟩ := ex.blocks (w957165 dep) X lt w405995
  let d : w704127 ζ (σ ^ 2) (w957165 dep) X := ⟨ex, lt, w405995, w283160⟩""",
                          "  obtain ⟨d, eventualApproximation⟩ := ex (w957165 dep) X lt w405995")
    source = replace_once(source, "d.w717544 hp2", "eventualApproximation hp2")
    # Membership is a support inclusion here, so the index is implicit.
    source = replace_once(source, "w230301.2 fun a ha => lt_of_le_of_lt h (w230301.1 hQ a ha)",
                          "fun _ ha => lt_of_le_of_lt h (hQ ha)")
    source = replace_once(source, "w560388.w846893.w049429 (G.w764462.w350706 (w578199 l) _)",
                          """RationalAbcReading.LocalEstimate.truncate_integerWittPoint_eq
      (p := p) (S := PrimeFieldClosure p) (z := fun t => ((z t : ZMod (p ^ n)).val : ℤ))
      (z' := z) (l := l) (n := dep l)
      (G.w764462.w350706 (w578199 l) (z l))""")
    return translate(source, names)


def ledger(archive, names):
    for module, source in archive.items():
        file = "RationalAbc/LocalEstimate/" + FILES[module] + ".lean"
        targets = {data: line for line, data in declarations(file, (ROOT / file).read_text(encoding="utf-8")).items()}
        for line, (kind, name) in declarations(module, source).items():
            target = READING + "." + translate(name, names)
            yield dict(project="project-11", source_module=module, source_line=line, source_name=name,
                       kind=kind, reading_name=target, reading_file=file,
                       reading_line=targets.pop((kind, target)))


def comparisons(directory):
    names = validate_model(directory) | NAMES
    archive = {module: original(directory, module) for module in FILES}
    leaf_count = original(directory, "P.M52671", (18, 22))
    support = "private " + translate(leaf_count, names)
    rows = list(ledger(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError(f"Stale or incomplete ledger for {TABLE}")
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("THEOREM_INSTANCES", "").replace("NAMES", targets)
    body = replay(archive, names).replace("section Words", support + "\nsection Words")
    return (f"noncomputable section\nnamespace {ISOLATED}\n"
            f"open {READING} {READING}.PrimeGeometry {READING}.PrimeGeometry.ResidueEvaluation\n"
            f"open {READING}.LinearSystems.Coordinates.GaussianGrid\n{body}\nend {ISOLATED}\nend\n"
            + check.replace("EXPECTED_VALUES", "0"))


SUITES = {TABLE: comparisons}
