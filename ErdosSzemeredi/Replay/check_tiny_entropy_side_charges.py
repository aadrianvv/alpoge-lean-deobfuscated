"""Replay the exact one-sided entropy charges used by the tiny-entropy estimate."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
DEFINITIONS = "P.Consequences.E.EntropySumProductStateDefinitions"
TARGET = "P.Consequences.C.ConditionalEntropyCrossEntropyBound"
EDITION_INPUTS = {
    DEFINITIONS: "957a117a0abdd72137857ce87e4ddb119c0475f0620b7ab76d3690a81417d80e",
    TARGET: "20909c50a8afa8bb8cce9ad586572730cf3e3ddb7e982243cbae2e7d1fcfbc60",
}
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropySideCharges.lean")
TEACHING = (Path("ErdosSzemeredi/TinyEntropySideCharges.lean"),)
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropySideCharges.lean")
ARCHIVES = {
    "Arithmetic_part4of14.tar.gz": (
        "2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef",
        {"M16015": "6ecd46a6861edb5948ef4b5fa6cbc23558fad087e9406fb000d7cbbdf055d576"},
    ),
    "Arithmetic_part5of14.tar.gz": (
        "4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a",
        {
            "M77800": "4655ee3a895a70274976fc3a9da4575315f8fea467c67a23d3d2f2163f33f062",
            "M81364": "784c09bcefee729069030b5f4a528bb41e618ae10cc4b5163f3a551f837640ec",
            "M79585": "56d46ea9e3b47454c74a716f5509f956c94ab2998aeba5fd0379809567b62d02",
        },
    ),
}


def check_digest(actual, expected, description):
    if actual != expected:
        raise ValueError(f"{description}: expected SHA-256 {expected}, got {actual}")


def read_archive_inputs(directory):
    sources = {}
    for filename, (expected_archive, members) in ARCHIVES.items():
        with (directory / filename).open("rb") as stream:
            digest = sha256()
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
            check_digest(digest.hexdigest(), expected_archive, filename)
            print(f"Verified {filename}: {expected_archive}", flush=True)
            stream.seek(0)
            with tarfile.open(fileobj=stream, mode="r:gz") as archive:
                for code, expected_member in members.items():
                    path = f"Arithmetic/project-03/src/P/{code}.lean"
                    with archive.extractfile(path) as member:
                        data = member.read()
                    check_digest(sha256(data).hexdigest(), expected_member, path)
                    print(f"Verified {path}: {expected_member}", flush=True)
                    sources[code] = data.decode("utf-8")
    return sources


def read_archive_members(directory):
    """Authenticate individually acquired members without claiming archive verification."""
    sources = {}
    for filename, (_, members) in ARCHIVES.items():
        for code, expected in members.items():
            path = directory / f"{code}.lean"
            data = path.read_bytes()
            check_digest(sha256(data).hexdigest(), expected, path)
            print(f"Verified original member {filename}:{path.name}: {expected}", flush=True)
            sources[code] = data.decode("utf-8")
    print("Archive-member verification only: no whole tarball checked", flush=True)
    return sources


def excerpt(source, first, last):
    return "".join(source.splitlines(keepends=True)[first - 1:last])


def build_archive_source(sources, reversible_definitions):
    structure = excerpt(sources["M77800"], 12, 14)
    if structure.replace("structure w403676 ", "structure FiniteDistribution ", 1) != excerpt(
        reversible_definitions, 18, 20
    ):
        raise ValueError("Archived and reversible finite-distribution structures do not agree")
    # Keep the original declarations and proof bodies in the selected snippets.
    # Close namespaces opened by the excerpts and expose the private references
    # without restating any of their types.
    return (
        f"import {DEFINITIONS}\n\n"
        "noncomputable section\n"
        "namespace w387988.w898504\n"
        "open Finset Real\n"
        "open scoped Pointwise Classical\n"
        "abbrev w403676 := ArithmeticResults.SumProduct2.FiniteDistribution\n"
        "namespace w403676\n"
        "variable {Ω Ω' α β γ : Type}\n"
        + excerpt(sources["M77800"], 19, 38)
        + "end w403676\n"
        + "end w387988.w898504\n\n"
        + excerpt(sources["M16015"], 6, 49)
        + "\nend w387988.w898504.w403676.w965567\n\n"
        + excerpt(sources["M81364"], 6, 124)
        + "\nend w387988.w898504.w403676.w826894\n\n"
        + "noncomputable section\n"
        + "namespace w387988.w898504\n"
        + "open Finset Real w403676.w965567 w403676.w826894\n"
        + "open scoped Classical\n"
        + excerpt(sources["M79585"], 37, 39)
        + "\n"
        + excerpt(sources["M79585"], 194, 197)
        + "\n"
        + excerpt(sources["M79585"], 217, 274)
        + "\n"
        + "abbrev archiveSideConditionalProb := @w403676.w826894.w460492\n"
        + "abbrev archiveSideConditionalMode := @w403676.w826894.w850790\n"
        + "abbrev archiveSideConditionalDeficit := @w403676.w826894.w782589\n"
        + "abbrev archiveConfidentMissCost := @w112648\n"
        + "abbrev archiveDiffuseCost := @w536440\n"
        + "abbrev archiveReserveErrorCost := @w918050\n"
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
    source.add_argument("--archive-dir", type=Path, help="directory with official archive parts 4 and 5")
    source.add_argument("--archive-members-dir", type=Path, help="directory with four exact original .lean members")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    if args.plan:
        print("Lake target:", TARGET)
        print("Original archives:", *ARCHIVES, sep="\n  ")
        print("Archive projection:", ARCHIVED)
        print("Teaching:", *TEACHING, CHECKER, sep="\n  ")
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_members_dir is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-members-dir DIR")
    archive_sources = (read_archive_inputs(args.archive_dir) if args.archive_dir is not None
                       else read_archive_members(args.archive_members_dir))
    checked = {}
    for module, expected in EDITION_INPUTS.items():
        path = ROOT / "Edition" / Path(*module.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        check_digest(sha256(data).hexdigest(), expected, path)
        checked[module] = data.decode("utf-8")
    archive_source = build_archive_source(archive_sources, checked[DEFINITIONS])
    print(f"Generated archive comparison SHA-256: {sha256(archive_source.encode('utf-8')).hexdigest()}", flush=True)

    subprocess.run(["lake", "build", "+" + TARGET], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True)
        archive_file.write_text(archive_source, encoding="utf-8", newline="\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(temporary) + os.pathsep + env["LEAN_PATH"]
        # The comparison is under a different top-level prefix, never P/.
        # Lean's prefix lookup would otherwise shadow the built Edition tree.
        for path in TEACHING:
            compile_module(path, ROOT, temporary, env)
        compile_module(ARCHIVED, temporary, temporary, env)
        compile_module(CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
