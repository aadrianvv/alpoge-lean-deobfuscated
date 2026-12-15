"""Replay the exact archive type and proof of the tiny-entropy refinement endpoint."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
import tarfile
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
RETAINED_DRIVER = Path(__file__).with_name("check_tiny_entropy_contraction.py")
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropyRefinement.lean")
REFINEMENT = Path("ErdosSzemeredi/TinyEntropyRefinement.lean")
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropyRefinement.lean")
ARCHITECTURE_ARCHIVE = "Arithmetic_part4of14.tar.gz"
ARCHITECTURE_MEMBER_SHA = "351362b3bfc473eaf3cc5aa9d87f46414940fb8b59506db0cd0ab179b2042f93"
PROJECTION_SHA = "98419e48a1431d3ad71ae9093abdded36a5bf001692a2929d054a7631fc241c5"
NAMESPACE_END = "\nend w387988.w898504\n"


def get_manifests(core):
    manifests = {name: (digest, dict(members)) for name, (digest, members) in core["ARCHIVES"].items()}
    manifests[ARCHITECTURE_ARCHIVE][1]["M46938"] = ARCHITECTURE_MEMBER_SHA
    return manifests


def load_members(args, manifests, check_digest):
    sources = {}
    if args.archive_members_dir is not None:
        for filename, (_, members) in manifests.items():
            for code, expected in members.items():
                path = args.archive_members_dir / f"{code}.lean"
                data = path.read_bytes()
                check_digest(sha256(data).hexdigest(), expected, path)
                print(f"Verified original member {filename}:{path.name}: {expected}", flush=True)
                sources[code] = data.decode("utf-8")
        print("Archive-member verification only: no whole tarball checked", flush=True)
        return sources

    for filename, (expected_archive, members) in manifests.items():
        with (args.archive_dir / filename).open("rb") as stream:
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


def build_archive_source(sources, definitions, retained, product, core):
    check_digest = core["check_digest"]
    projection = retained["build_archive_source"](sources, definitions, product, core)
    check_digest(sha256(projection.encode("utf-8")).hexdigest(),
                 retained["PROJECTION_SHA"], "earlier retained-estimate projection")
    if not projection.endswith(NAMESPACE_END):
        raise ValueError("Earlier retained projection no longer closes the expected namespace")
    excerpt = core["excerpt"]
    architecture = sources["M46938"]
    return (
        projection[:-len(NAMESPACE_END)]
        + "\n\n"
        + excerpt(architecture, 12, 15)
        + "\n"
        + excerpt(architecture, 25, 29)
        + "\n"
        + excerpt(architecture, 60, 60)
        + "\n"
        + excerpt(sources["M79585"], 366, 371)
        + NAMESPACE_END
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with official archive parts 4 and 5")
    source.add_argument("--archive-members-dir", type=Path, help="directory with five exact original Lean files")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    retained = runpy.run_path(str(RETAINED_DRIVER))
    product = runpy.run_path(str(retained["PRODUCT_DRIVER"]))
    core = runpy.run_path(str(product["SIDE_DRIVER"]))
    target = core["TARGET"]
    manifests = get_manifests(core)
    teaching = (*product["TEACHING"], retained["BUDGET"], retained["CONTRACTION"], REFINEMENT)
    if args.plan:
        print("Lake target:", target)
        for filename, (_, members) in manifests.items():
            print(f"{filename}: {', '.join(members)}")
        print("Teaching:", *teaching, CHECKER, sep="\n  ")
        print("Archive projection:", ARCHIVED, PROJECTION_SHA)
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_members_dir is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-members-dir DIR")
    check_digest = core["check_digest"]
    archive_sources = load_members(args, manifests, check_digest)
    checked = {}
    for module, expected in core["EDITION_INPUTS"].items():
        path = ROOT / "Edition" / Path(*module.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        check_digest(sha256(data).hexdigest(), expected, path)
        checked[module] = data.decode("utf-8")
    merged_log_loss = ROOT / teaching[0]
    check_digest(sha256(merged_log_loss.read_bytes()).hexdigest(),
                 product["MERGED_LOG_LOSS_SHA"], merged_log_loss)
    archive_source = build_archive_source(archive_sources, checked[core["DEFINITIONS"]], retained, product, core)
    check_digest(sha256(archive_source.encode("utf-8")).hexdigest(), PROJECTION_SHA, ARCHIVED)
    print(f"Generated archive comparison SHA-256: {PROJECTION_SHA}", flush=True)

    subprocess.run(["lake", "build", "+" + target], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True, exist_ok=True)
        archive_file.write_text(archive_source, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join((str(temporary), env["LEAN_PATH"]))
        for path in teaching:
            core["compile_module"](path, ROOT, temporary, env)
        core["compile_module"](ARCHIVED, temporary, temporary, env)
        core["compile_module"](CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
