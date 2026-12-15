"""Replay the exact two-regime exponential and dyadic copy-entropy thresholds."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
REPLAY = Path(__file__).resolve().parent
ARCHIVED = Path("ErdosSzemerediArchive/CopyEntropyThreshold.lean")
TEACHING = Path("ErdosSzemeredi/CopyEntropyThreshold.lean")
CHECKER = Path("ErdosSzemeredi/Replay/CheckCopyEntropyThreshold.lean")
PROJECTION_SHA = "3bdc5bdebb37f1bb68d2b78726f051d90afce876f29015886c13ca04ead82a2c"
NEW_MEMBERS = {
    "Arithmetic_part4of14.tar.gz": {
        "M07443": "0825b58945cb4d8fbe2797f03f4ff7c6d8cfefe96bd5764e53018594b45d33ea",
        "M58859": "268e0c07d211e5aa6b1c61229592b5b50b908d73ed983ec5e710faf0c781e3c6",
        "M10633": "2c7c7422547a991d0aa54b31dedb5246dbeee435f62273c98c0c77f0f3ede7a0",
    },
    "Arithmetic_part5of14.tar.gz": {
        "M90936": "5e01c577a486f6bf146c5e457ced82d41305a285c8d69d6b183ac815ef4d3b86",
        "M96991": "fd8a904c3472d9791dd3a091aa198838a349222dab8311e3c6c633a9497eafc7",
        "M63642": "ce792d3140973cac7c3d2fb4272a1f83c533e86da64f85f9f8e7f6a095586e71",
        "M64160": "335eebb5eff4b57d4763d36ae6a2bd7bb720368451b1c0bf9024e16635ba188e",
    },
}


COLLISION_EDITION_INPUTS = {
    "P.Consequences.P.PredictionFromCoupledDisagreement":
        "9aca0c940c92e08c6a17356fe5e9954afb3d6eb026f66ac5b11346dc602f182e",
    "P.Consequences.R.RestrictedProductMinimumExpectation":
        "e47a894f41b455240a62823f577ace9cf1abaa653d5b28df9c9630105c06cb60",
}
LAWS = Path("ErdosSzemeredi/ConditionalEntropyLaws.lean")
COLLISION = Path("ErdosSzemeredi/CopyDisagreementEntropy.lean")


def prerequisites():
    tiny = runpy.run_path(str(REPLAY / "check_tiny_entropy_refinement.py"))
    retained = runpy.run_path(str(tiny["RETAINED_DRIVER"]))
    product = runpy.run_path(str(retained["PRODUCT_DRIVER"]))
    core = runpy.run_path(str(product["SIDE_DRIVER"]))
    return tiny, retained, product, core


def get_manifests(tiny, core):
    manifests = tiny["get_manifests"](core)
    check_digest = core["check_digest"]
    for name, new_members in NEW_MEMBERS.items():
        _, members = manifests[name]
        for code, expected in new_members.items():
            if code in members:
                check_digest(members[code], expected, f"{name}:{code}")
            members[code] = expected
    return manifests


def build_archive_source(sources, definitions, tiny, retained, product, core):
    check_digest = core["check_digest"]
    tiny_projection = tiny["build_archive_source"](sources, definitions, retained, product, core)
    check_digest(sha256(tiny_projection.encode("utf-8")).hexdigest(),
                 tiny["PROJECTION_SHA"], "frozen tiny refinement projection")

    excerpt = core["excerpt"]

    def piece(code, start, end):
        return excerpt(sources[code], start, end)

    # Keep one shared original distribution and one set of architecture
    # propositions, then re-elaborate all three original input proofs and
    # the literal threshold proof. No source body or theorem type is replaced.
    return (
        "import Mathlib.Analysis.Complex.ExponentialBounds\n"
        + tiny_projection
        + "\nnamespace w387988.w898504\n"
        + "open Finset Real\nopen scoped Pointwise Classical\n"
        + piece("M46938", 17, 21)
        + "\n"
        + piece("M46938", 31, 36)
        + piece("M46938", 61, 61)
        + "\nend w387988.w898504\n\n"
        + piece("M90936", 6, 221)
        + "\nnamespace w387988.w898504.w403676\n"
        + "abbrev archivedThresholdRefinementLaw := @w664001\n"
        + "end w387988.w898504.w403676\n"
        + "\n"
        + piece("M96991", 6, 135)
        + "\n"
        + piece("M07443", 6, 83)
        + "\n"
        + piece("M63642", 6, 86)
        + "\n"
        + piece("M58859", 9, 193)
        + "\nnamespace w387988.w898504.w363232\n\n"
        + piece("M64160", 12, 12)
        + "\nend w387988.w898504.w363232\n\n"
        + piece("M10633", 9, 132)
        + "\nabbrev archivedCopyPredictionErrorLeHalfTinyBudget := @w261663\n"
        + piece("M10633", 133, 133)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with official archive parts 4 and 5")
    source.add_argument("--archive-members-dir", type=Path, help="directory with twelve exact original Lean files")
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    args = parser.parse_args()
    tiny, retained, product, core = prerequisites()
    manifests = get_manifests(tiny, core)
    inputs = {**core["EDITION_INPUTS"], **COLLISION_EDITION_INPUTS}
    teaching = (*product["TEACHING"], retained["BUDGET"], retained["CONTRACTION"],
                tiny["REFINEMENT"], LAWS, COLLISION, TEACHING)
    if args.plan:
        print("Lake targets:", *inputs, sep="\n  ")
        for filename, (_, members) in manifests.items():
            print(f"{filename}: {', '.join(members)}")
        print("Teaching:", *teaching, CHECKER, sep="\n  ")
        print("Archive projection:", ARCHIVED, PROJECTION_SHA)
        return
    if not os.environ.get("LEAN_PATH") or (args.archive_dir is None and args.archive_members_dir is None):
        parser.error("Use lake env with --archive-dir DIR or --archive-members-dir DIR")
    check_digest = core["check_digest"]
    sources = tiny["load_members"](args, manifests, check_digest)
    checked = {}
    for module, expected in inputs.items():
        path = ROOT / "Edition" / Path(*module.split(".")).with_suffix(".lean")
        data = path.read_bytes()
        check_digest(sha256(data).hexdigest(), expected, path)
        checked[module] = data.decode("utf-8")
    merged_log_loss = ROOT / teaching[0]
    check_digest(sha256(merged_log_loss.read_bytes()).hexdigest(),
                 product["MERGED_LOG_LOSS_SHA"], merged_log_loss)
    projection = build_archive_source(
        sources, checked[core["DEFINITIONS"]], tiny, retained, product, core
    )
    check_digest(sha256(projection.encode("utf-8")).hexdigest(), PROJECTION_SHA, ARCHIVED)
    print(f"Generated archive comparison SHA-256: {PROJECTION_SHA}", flush=True)

    subprocess.run(["lake", "build", *("+" + module for module in inputs)], cwd=ROOT, check=True)
    with TemporaryDirectory() as work:
        temporary = Path(work)
        archive_file = temporary / ARCHIVED
        archive_file.parent.mkdir(parents=True, exist_ok=True)
        archive_file.write_text(projection, encoding="utf-8", newline="\n")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join((str(temporary), env["LEAN_PATH"]))
        for path in teaching:
            core["compile_module"](path, ROOT, temporary, env)
        core["compile_module"](ARCHIVED, temporary, temporary, env)
        core["compile_module"](CHECKER, ROOT, temporary, env)


if __name__ == "__main__":
    main()
