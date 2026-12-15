"""Recheck P.M43550 on the four used projections of the residue laws."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-residue-selectors"
MODULE = "P.M43550"
FILE = "RationalAbc/LocalEstimate/GaussianData.lean"
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w779380": "GaussianGrid",
    "w075803": "ResidueGeometry", "w080701": "Sampling", "w049257": "Selectors",
    "w131897": "Sample", "w630197": "PrimeModel", "w745122": "ResidueFamily",
    "w369767": "UniformSample", "w216828": "LinearLaws",
    "w903466": "MetricCone", "w530770": "coneInner",
    "v376252": "RationalAbcReading.Preliminary.Exchange.gramKernel",
    "w381257": "ShiftedBoxEstimate.coneSum",
    "w174216": "levelSelector", "w119480": "levelSelector_zero", "w978772": "levelSelector_succ",
    "w483902": "apply_zero", "w338109": "apply_sum", "w604890": "apply_levelSelector_succ",
    "w011158": "coneInner_apply_add", "w460754": "coneInner_levelSelector",
}


def ledger(source):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    scope = READING + ".LinearSystems.Coordinates.GaussianGrid.Selectors."
    targets = {item: line for line, item in index(FILE, text).items() if item[1].startswith(scope)}
    for line, (kind, name) in index(MODULE, source).items():
        target = READING + "." + rename(name, NAMES, MODULE)
        loc = targets.pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=loc)
    if targets:
        raise ValueError("Unmapped selector declarations")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check residue selector ledger")
    # Keep all binders in the four clauses. Neither κ₁ nor l occurs
    # in the four kept fields, so neither argument survives the projection.
    fields = original(directory, "P.M46990", (37, 45))
    prefix = rename(fields.replace("w216828", "SelectorPremises"), NAMES, "P.M46990")
    # Retain the two unused parameters here and show that the projection
    # is a Lean term. The remaining nine laws are never invoked.
    projection = """
example {W : Sampling.PrimeModel p} {n : ℕ} {ζ : ResidueFamily W n}
    {κ κ₁ : ℝ} {l : ℝ≥0} (h : SelectorPremises ζ κ κ₁ l) : LinearLaws ζ κ :=
  ⟨h.add, h.smul, h.gram, h.sub⟩
"""
    fields = fields.replace("(κ κ₁ : ℝ) (l : ℝ≥0)", "(κ : ℝ)")
    laws = rename(fields, NAMES, "P.M46990")
    body = stripped(source).replace("{κ κ₁ : ℝ} {l : ℝ≥0}", "{κ : ℝ}")
    body = body.replace("w216828 ζ κ κ₁ l", "w216828 ζ κ")
    body = body.replace("w075803.v376252", "v376252")
    body = rename(body, NAMES, MODULE).replace("open MetricCone LinearSystems.Sampling",
                                               f"open MetricCone {READING}.LinearSystems.Sampling")
    # Verify the actual specializations of the two reusable expressions.
    kernel = original(directory, "P.M68977", (29, 30))
    # Compare the actual definition in Lean, including its implicit instance parameter.
    kernel = kernel.replace("def v376252 ", "def sourceGramKernel ")
    kernel += """
example (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) :
    sourceGramKernel σ n κ = RationalAbcReading.Preliminary.Exchange.gramKernel σ n κ := rfl
"""
    fold = original(directory, "P.M28661", (28, 28))
    if fold.strip() != "def w381257 {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0":
        raise ValueError("Check the cone sum source")
    fold = """example {X σ : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
    (s : Finset σ) (u : σ → X) :
    ShiftedBoxEstimate.coneSum s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl"""
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("THEOREM_INSTANCES", "")
    law_check = check.replace("NAMES", "`" + READING + ".LinearSystems.ResidueGeometry.LinearLaws")
    return f"""noncomputable section
namespace {ISOLATED}
open RationalAbcReading.Lifts {READING}.LinearSystems
open MetricCone
open scoped NNReal BigOperators
{kernel}
{fold}
namespace LinearSystems.ResidueGeometry
open {READING}.LinearSystems.Sampling {READING}.LinearSystems.ResidueGeometry
variable {{p : ℕ}} [Fact p.Prime] [NeZero p]
{laws}
{prefix}
{projection}
end LinearSystems.ResidueGeometry
{body}
end {ISOLATED}
end
""" + law_check.replace("EXPECTED_VALUES", "0") + check.replace("NAMES", targets).replace("EXPECTED_VALUES", "1")


SUITES = {TABLE: comparisons}
