"""Replay the exact retained product contraction, without the observation refinement."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
PRODUCT_DRIVER = Path(__file__).with_name("check_tiny_entropy_product_average.py")
ARCHIVED = Path("ErdosSzemerediArchive/TinyEntropyContraction.lean")
BUDGET = Path("ErdosSzemeredi/TinyEntropyBudget.lean")
CONTRACTION = Path("ErdosSzemeredi/TinyEntropyContraction.lean")
CHECKER = Path("ErdosSzemeredi/Replay/CheckTinyEntropyContraction.lean")
PROJECTION_SHA = "6fa030a2d176b6bd84d5acf04f190fadcf4858c84e1045478fdc0fe550589681"
LIFT_MARKER = "\nabbrev archivedFiveChargesAverageOverIndependentPair := @w841149\n\n"


def build_archive_source(sources, definitions, product, core):
    check_digest = core["check_digest"]
    product_projection = product["build_archive_source"](sources, definitions, core)
    check_digest(sha256(product_projection.encode("utf-8")).hexdigest(),
                 product["PROJECTION_SHA"], "earlier product projection")
    if product_projection.count(LIFT_MARKER) != 1:
        raise ValueError("Earlier product projection no longer has the expected exact cutpoint")
    prefix, _, _ = product_projection.partition(LIFT_MARKER)
    excerpt = core["excerpt"]
    raw = sources["M79585"]
    return (
        prefix
        + "\n\n"
        + excerpt(raw, 37, 43)
        + "\n"
        + excerpt(raw, 172, 197)
        + "\n"
        + excerpt(raw, 217, 274)
        + "\n"
        + excerpt(raw, 276, 364)
        + "\nabbrev archivedLabelledSumEntropyContractsOfTinySides := @w647240\n"
        + "\nend w387988.w898504\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with official archive parts 4 and 5")
    source.add_argument("--archive-members-dir", type=Path, help="directory with four exact original Lean files")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    product = runpy.run_path(str(PRODUCT_DRIVER))
    core = runpy.run_path(str(product["SIDE_DRIVER"]))
    target = core["TARGET"]
    teaching = (*product["TEACHING"], BUDGET, CONTRACTION)
    if args.plan:
        print("Lake target:", target)
        print("Raw inputs:", *core["ARCHIVES"], sep="\n  ")
        print("Teaching:", *teaching, CHECKER, sep="\n  ")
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
    merged_log_loss = ROOT / teaching[0]
    check_digest(sha256(merged_log_loss.read_bytes()).hexdigest(),
                 product["MERGED_LOG_LOSS_SHA"], merged_log_loss)
    archive_source = build_archive_source(archive_sources, checked[core["DEFINITIONS"]], product, core)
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
        for path in teaching:
            core["compile_module"](path, ROOT, temporary, env)
        core["compile_module"](ARCHIVED, temporary, temporary, env)
        core["compile_module"](CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
