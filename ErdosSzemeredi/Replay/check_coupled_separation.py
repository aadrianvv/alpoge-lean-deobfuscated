"""Replay the exact coupled-separation theorem without building its full entry."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory
import tarfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "P.Consequences.C.CoupledSeparationWithLargeProductFibres"
SUPPORT = "P.Consequences.R.ResiduePredictionCopyBound"
DEFINITIONS = "P.Consequences.E.EntropySumProductStateDefinitions"
ARCHITECTURE = "P.Consequences.S.SumProductProofArchitecture"
TARGETS = (
    "P.Consequences.V.ValuationSubgroupsAndResidues",
    "P.Consequences.E.EntropyLawsAndCouplingMarginals",
    "P.Consequences.C.ConditionalCopyFibreCounting",
)
# The exact transitive Edition closure of TARGETS. Lean resolves a top-level
# module prefix once, so a temporary P/ must contain the built boundary too.
BUILT_MODULES = TARGETS + (
    DEFINITIONS,
    "P.Consequences.N.NumberFieldSumProductStatements",
    "P.Vojta.E.EffectiveGrowthAndPolynomialPredicates",
)
SOURCE_DIGESTS = {
    SOURCE: "4e51f4f23879ed8cedb17bae082b364fb673db2787fc3a0967a3278be890f6cb",
    SUPPORT: "71f01d32944827cac8aea9104d4a992659531fdc83baae5fa9d5674703fca92a",
}
ARCHIVE_DIGESTS = {
    "M44599": "0f09e37a8034993ab42c21b6a60aa1570f053701600d8f033840dc45e35d9d0b",
    "M43052": "3cadff64da31344d5e9d777e9d3b45e07b48e1d65417dadc6256f00865f54b60",
}
TEACHING = (
    Path("ErdosSzemeredi/ConditionalCopyMarginals.lean"),
    Path("ErdosSzemeredi/ConditionalCopyHalfDensity.lean"),
    Path("ErdosSzemeredi/CoupledSeparation.lean"),
    Path("ErdosSzemeredi/Replay/CheckCoupledSeparation.lean"),
)


def module_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def check_digest(data, expected, description):
    actual = sha256(data).hexdigest()
    if actual != expected:
        raise ValueError(f"{description}: expected SHA-256 {expected}, got {actual}")


def check_archive(archive_dir):
    with (archive_dir / "Arithmetic_part4of14.tar.gz").open("rb") as stream:
        archive_digest = "2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef"
        if sha256_stream(stream) != archive_digest:
            raise ValueError("MIT archive part 4 failed its SHA-256 check")
        stream.seek(0)
        with tarfile.open(fileobj=stream, mode="r:gz") as archive:
            for module, digest in ARCHIVE_DIGESTS.items():
                member = f"Arithmetic/project-03/src/P/{module}.lean"
                with archive.extractfile(member) as source:
                    check_digest(source.read(), digest, member)


def sha256_stream(stream):
    digest = sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(chunk)
    return digest.hexdigest()


def read_reversible(module):
    path = ROOT / "Edition" / module_path(module)
    data = path.read_bytes()
    check_digest(data, SOURCE_DIGESTS[module], path)
    return data.decode("utf-8").splitlines(keepends=True)


def project_sources(directory):
    """Keep retained declaration bodies verbatim; change imports, not hypotheses."""
    support = read_reversible(SUPPORT)
    # P.M43052, archive lines 16–35 (reversible lines 21–40).
    # Retain the original header and variables, dropping namespaces used only later.
    support_projection = (
        support[:6] + [f"public import {DEFINITIONS}\n"] + support[11:15]
        + ["open Finset NumberField IsDedekindDomain\n"] + support[16:40]
        + ["\nend ArithmeticResults.SumProduct2.ResiduePredictionCopyBound\n"]
    )
    source = read_reversible(SOURCE)
    # P.M44599: keep every declaration verbatim. The removed architecture import
    # supplies no names not already in the retained direct dependencies.
    removed = f"public import {ARCHITECTURE}\n"
    if source.count(removed) != 1:
        raise ValueError("Expected exactly one broad architecture import")
    source_projection = [line for line in source if line != removed]
    for module, lines in ((SUPPORT, support_projection), (SOURCE, source_projection)):
        path = directory / module_path(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(lines), encoding="utf-8", newline="\n")


def include_built_boundary(directory, lean_path):
    """Combine the temporary projections and their built imports under one P/."""
    roots = (ROOT / entry for entry in lean_path.split(os.pathsep))
    lake_root = next(
        (root for root in roots if (root / "P").is_dir() or (root / "P.olean").is_file()),
        None,
    )
    if lake_root is None:
        raise ValueError("No built P module prefix in the inherited LEAN_PATH")

    for module in BUILT_MODULES:
        relative = module_path(module)
        required = lake_root / relative.with_suffix(".olean")
        if not required.is_file():
            raise ValueError(f"Missing built module {module}: {required}")
        for suffix in (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir"):
            artifact = relative.with_suffix(suffix)
            source = lake_root / artifact
            if source.is_file():
                destination = directory / artifact
                destination.parent.mkdir(parents=True, exist_ok=True)
                copyfile(source, destination)


def check(path, source_root, output_root, env):
    output = output_root / path.with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    print("Checking", path, flush=True)
    subprocess.run(
        ["lean", "-R", str(source_root), "-DautoImplicit=false",
         "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
         "-o", str(output), str(source_root / path)],
        cwd=ROOT, env=env, check=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="show inputs without invoking Lean")
    parser.add_argument("--archive-dir", type=Path, help="also check the MIT part 4 archive")
    args = parser.parse_args()
    if args.plan:
        print("Lake targets:", *TARGETS, sep="\n  ")
        print("Projected:", SUPPORT + " (reversible lines 21–40 only)", SOURCE, sep="\n  ")
        print("Teaching:", *TEACHING, sep="\n  ")
        return
    if not os.environ.get("LEAN_PATH"):
        parser.error("Use lake env python3 ErdosSzemeredi/Replay/check_coupled_separation.py")
    if args.archive_dir:
        check_archive(args.archive_dir)
    with TemporaryDirectory() as work:
        directory = Path(work)
        project_sources(directory)
        subprocess.run(["lake", "build", *("+" + target for target in TARGETS)],
                       cwd=ROOT, check=True)
        env = os.environ.copy()
        include_built_boundary(directory, env["LEAN_PATH"])
        env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
        for module in (SUPPORT, SOURCE):
            check(module_path(module), directory, directory, env)
        for path in TEACHING:
            check(path, ROOT, directory, env)


if __name__ == "__main__":
    main()
