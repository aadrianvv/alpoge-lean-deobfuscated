"""Replay the exact cutpoint from predictor log loss to five product-averaged charges."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SIDE_DRIVER = Path(__file__).with_name("check_tiny_entropy_side_charges.py")
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropyProductAverage.lean")
TEACHING = tuple(Path("ErdosSzemeredi") / (name + ".lean") for name in (
    "ConditionalCrossEntropy", "TinyEntropyPrediction", "TinyEntropySideCharges", "TinyEntropyProductAverage",
))
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropyProductAverage.lean")
MERGED_LOG_LOSS_SHA = "089177a0950ada0a5e8442cb6a76d4c1a3dfb0febe3a67bca9903c6f86fe8a8a"
PROJECTION_SHA = "a21a51548ede1350e79bd3821894c0619b167363d23fa706b5f1bb665a40a15b"
LIFT_HEADER = "-- The following statement exposes the local goal of w647240 immediately\n-- after line 346. Its proof below is the original prefix, not its suffix.\ntheorem archivedLabelledSumEntropyLeFiveAveragedCharges {Ω₁ Ω₂ G α β : Type} [AddCommGroup G]\n    (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)\n    (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) {δ : ℝ} (hδ1 : δ ≤ 1 / 4) :\n    let l₁ : Ω₁ → ℝ := fun a => -Real.log (w460492 μ₁ x al (x a) (al a))\n    let l₂ : Ω₂ → ℝ := fun b => -Real.log (w460492 μ₂ y be (y b) (be b))\n    let f₁ : Ω₁ → ℝ := fun a => if w782589 μ₁ x al (al a) ≤ δ then 0 else 1\n    let f₂ : Ω₂ → ℝ := fun b => if w782589 μ₂ y be (be b) ≤ δ then 0 else 1\n    let e₁ : Ω₁ → ℝ := fun a => if w782589 μ₁ x al (al a) ≤ δ ∧ x a ≠ w850790 μ₁ x al (al a) then 1 else 0\n    let e₂ : Ω₂ → ℝ := fun b => if w782589 μ₂ y be (be b) ≤ δ ∧ y b ≠ w850790 μ₂ y be (be b) then 1 else 0\n    let a₁ : Ω₁ → ℝ := fun a =>\n      (if w782589 μ₁ x al (al a) ≤ δ then 2 * w782589 μ₁ x al (al a) else 0) + Real.log 3 * e₁ a\n    let a₂ : Ω₂ → ℝ := fun b =>\n      (if w782589 μ₂ y be (be b) ≤ δ then 2 * w782589 μ₂ y be (be b) else 0) + Real.log 3 * e₂ b\n    (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤\n      μ₁.v359787 f₁ * μ₂.v359787 l₂ + μ₁.v359787 l₁ * μ₂.v359787 f₂ +\n      μ₁.v359787 a₁ + μ₂.v359787 a₂ + 2 * μ₁.v359787 l₁ * μ₂.v359787 e₂ := by\n"


def build_archive_source(sources, definitions, core):
    excerpt = core["excerpt"]
    def piece(code, start, end):
        return excerpt(sources[code], start, end)

    original_structure = piece("M77800", 12, 14)
    if original_structure.replace("structure w403676 ", "structure FiniteDistribution ", 1) != excerpt(
        definitions, 18, 20
    ):
        raise ValueError("Archived and reversible finite-distribution structures do not agree")
    return (
        f'import {core["DEFINITIONS"]}\n'
        "import Mathlib.Algebra.BigOperators.Field\n"
        "import Mathlib.Analysis.SpecialFunctions.Log.Basic\n"
        "import Mathlib.Tactic.Abel\n"
        "import Mathlib.Tactic.Linarith\n"
        "import Mathlib.Tactic.NormNum\n"
        "import Mathlib.Tactic.Ring\n\n"
        "noncomputable section\n"
        "namespace w387988.w898504\n"
        "open Finset Real\n"
        "open scoped Pointwise Classical\n"
        "abbrev w403676 := ArithmeticResults.SumProduct2.FiniteDistribution\n"
        "namespace w403676\n"
        "variable {Ω Ω' α β γ : Type}\n"
        + piece("M77800", 19, 38)
        + "end w403676\nend w387988.w898504\n\n"
        + piece("M16015", 6, 99)
        + "\nend w387988.w898504.w403676.w965567\n\n"
        + piece("M81364", 6, 124)
        + "\nend w387988.w898504.w403676.w826894\n\n"
        + "noncomputable section\nnamespace w387988.w898504\n"
        + "open Finset Real w403676.w965567 w403676.w826894\n"
        + "open scoped Classical\n"
        + piece("M79585", 12, 35)
        + "\n"
        + piece("M79585", 45, 170)
        + "\n"
        + piece("M79585", 200, 215)
        + "\nabbrev archivedFiveChargesAverageOverIndependentPair := @w841149\n\n"
        + LIFT_HEADER
        # The archived prefix still ends at its original factorization tactic
        # (346). Only the header, alias and closing substitutions are new.
        + piece("M79585", 299, 346)
        + "    subst hℓ₁ hℓ₂ hF₁ hF₂ w371426 w463963 hA₁ hA₂\n"
        + "    exact le_rfl\n\nend w387988.w898504\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with official archive parts 4 and 5")
    source.add_argument("--archive-members-dir", type=Path, help="directory with four exact original Lean files")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    core = runpy.run_path(str(SIDE_DRIVER))
    target = core["TARGET"]
    if args.plan:
        print("Lake target:", target)
        print("Raw inputs:", *core["ARCHIVES"], sep="\n  ")
        print("Teaching:", *TEACHING, CHECKER, sep="\n  ")
        print("Archive projection:", ARCHIVED, PROJECTION_SHA)
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_members_dir is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-members-dir DIR")
    archive_sources = (core["read_archive_inputs"](args.archive_dir) if args.archive_dir is not None
                       else core["read_archive_members"](args.archive_members_dir))
    checked = {}
    check_digest = core["check_digest"]
    for module, expected in core["EDITION_INPUTS"].items():
        path = ROOT / "Edition" / Path(*module.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        check_digest(sha256(data).hexdigest(), expected, path)
        checked[module] = data.decode("utf-8")
    merged_log_loss = ROOT / TEACHING[0]
    check_digest(sha256(merged_log_loss.read_bytes()).hexdigest(), MERGED_LOG_LOSS_SHA, merged_log_loss)
    archive_source = build_archive_source(archive_sources, checked[core["DEFINITIONS"]], core)
    check_digest(sha256(archive_source.encode("utf-8")).hexdigest(), PROJECTION_SHA, ARCHIVED)
    print(f"Generated archive comparison SHA-256: {PROJECTION_SHA}", flush=True)

    subprocess.run(["lake", "build", "+" + target], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True)
        archive_file.write_text(archive_source, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join((str(temporary), env["LEAN_PATH"]))
        for path in TEACHING:
            core["compile_module"](path, ROOT, temporary, env)
        core["compile_module"](ARCHIVED, temporary, temporary, env)
        core["compile_module"](CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
