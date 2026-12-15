"""Compare the scalar tiny-entropy budget with its original archived proof."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
MATHLIB = (
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Ring",
)
TEACHING = Path("ErdosSzemeredi/TinyEntropyBudget.lean")
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropyBudget.lean")
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropyBudget.lean")
KERNEL_REPLAY = ROOT / "ErdosSzemeredi/Replay/check_tiny_entropy_prediction.py"


def build_archive_source(source, kernel):
    kernel["check_digest"](sha256(source).hexdigest(), kernel["MEMBER_SHA256"], kernel["MEMBER"])
    return (
        "".join(f"import {module}\n" for module in MATHLIB)
        + "\nnoncomputable section\n"
        + "namespace w387988.w898504\n"
        + "open Finset Real\n"
        + "open scoped Classical\n\n"
        + kernel["excerpt"](source.decode("utf-8"), 172, 192)
        + "\nabbrev archiveTinyEntropyBudget := @w373111\n"
        + "end w387988.w898504\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with the official MIT part 5")
    source.add_argument("--archive-member", type=Path, help="exact original M79585.lean member bytes")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    if args.plan:
        print("Mathlib targets:", *MATHLIB, sep="\n  ")
        print("Archive projection: project-03 P.M79585 lines 172–192")
        print("Teaching and comparison:", TEACHING, ARCHIVED, CHECKER, sep="\n  ")
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_member is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-member FILE")
    # Reuse the same source authentication and compilation recipe as the
    # chapter kernel. run_path does not invoke its main or write a .pyc.
    kernel = runpy.run_path(str(KERNEL_REPLAY))
    if args.archive_dir is not None:
        original = kernel["read_official_archive"](args.archive_dir)
    else:
        original = args.archive_member.read_bytes()
        print("Archive-member verification only: no whole tarball checked", flush=True)
    archive_source = build_archive_source(original, kernel)
    print(f"Verified {kernel['MEMBER']}: {kernel['MEMBER_SHA256']}", flush=True)
    print(f"Generated archive projection SHA-256: {sha256(archive_source.encode('utf-8')).hexdigest()}", flush=True)

    subprocess.run(["lake", "build", *("+" + module for module in MATHLIB)], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True)
        archive_file.write_text(archive_source, encoding="utf-8", newline="\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(temporary) + os.pathsep + env["LEAN_PATH"]
        compile_module = kernel["compile_module"]
        compile_module(TEACHING, ROOT, temporary, env)
        compile_module(ARCHIVED, temporary, temporary, env)
        compile_module(CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
