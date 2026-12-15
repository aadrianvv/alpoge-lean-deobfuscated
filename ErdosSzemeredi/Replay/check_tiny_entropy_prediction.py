"""Replay the exact Mathlib-only tiny-entropy prediction kernel."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = "Arithmetic_part5of14.tar.gz"
ARCHIVE_SHA256 = "4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a"
MEMBER = "Arithmetic/project-03/src/P/M79585.lean"
MEMBER_SHA256 = "56d46ea9e3b47454c74a716f5509f956c94ab2998aeba5fd0379809567b62d02"
MATHLIB = (
    "Mathlib.Algebra.BigOperators.Field",
    "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "Mathlib.Tactic.Abel",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Ring",
)
TEACHING = Path("ErdosSzemeredi/TinyEntropyPrediction.lean")
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropyPrediction.lean")
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropyPrediction.lean")


def check_digest(actual, expected, description):
    if actual != expected:
        raise ValueError(f"{description}: expected SHA-256 {expected}, got {actual}")


def read_official_archive(directory):
    with (directory / ARCHIVE).open("rb") as stream:
        digest = sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
        check_digest(digest.hexdigest(), ARCHIVE_SHA256, ARCHIVE)
        print(f"Verified official {ARCHIVE}: {ARCHIVE_SHA256}", flush=True)
        stream.seek(0)
        with tarfile.open(fileobj=stream, mode="r:gz") as archive:
            with archive.extractfile(MEMBER) as member:
                return member.read()


def excerpt(source, first, last):
    return "".join(source.splitlines(keepends=True)[first - 1:last])


def build_archive_source(source):
    check_digest(sha256(source).hexdigest(), MEMBER_SHA256, MEMBER)
    text = source.decode("utf-8")
    # Keep the helper and all kernel definitions and bodies literally. Their
    # original module header would pull non-kernel imports from the full proof.
    return (
        "".join(f"import {module}\n" for module in MATHLIB)
        + "\nnoncomputable section\n"
        + "namespace w387988.w898504\n"
        + "open Finset Real\n"
        + "open scoped Classical\n\n"
        + excerpt(text, 28, 35)
        + "\n"
        + excerpt(text, 45, 170)
        + "\n"
        + "abbrev archiveTinyEntropyScore := @w542286\n"
        + "abbrev archiveScoreNonnegative := @w282293\n"
        + "abbrev archiveScoreTotal := @w403055\n"
        + "abbrev archiveObservedPositive := @w974208\n"
        + "abbrev archiveScoreLogLoss := @w820709\n\n"
        + "end w387988.w898504\n"
    )


def compile_module(path, source_root, output_root, env):
    output = output_root / path.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print("Checking", path, flush=True)
    subprocess.run(
        ["lean", "-R", str(source_root), "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DmaxSynthPendingDepth=3", "-o", str(output), str(source_root / path)],
        cwd=ROOT, env=env, check=True,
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
        print("Archive projection:", MEMBER, "lines 28–35 and 45–170")
        print("Teaching and comparison:", TEACHING, ARCHIVED, CHECKER, sep="\n  ")
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_member is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-member FILE")
    if args.archive_dir is not None:
        original = read_official_archive(args.archive_dir)
    else:
        original = args.archive_member.read_bytes()
        print("Archive-member verification only: no whole tarball checked", flush=True)
    archive_source = build_archive_source(original)
    print(f"Verified {MEMBER}: {MEMBER_SHA256}", flush=True)
    print(f"Generated archive projection SHA-256: {sha256(archive_source.encode('utf-8')).hexdigest()}", flush=True)

    subprocess.run(["lake", "build", *("+" + module for module in MATHLIB)], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True)
        archive_file.write_text(archive_source, encoding="utf-8", newline="\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(temporary) + os.pathsep + env["LEAN_PATH"]
        # The teaching file is elaborated before the archive module exists.
        compile_module(TEACHING, ROOT, temporary, env)
        compile_module(ARCHIVED, temporary, temporary, env)
        compile_module(CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
