"""Check the project-03 teaching files without changing Lake's build config."""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
IMPORT = re.compile(r"^import ([\w.]+)\s*$", re.MULTILINE)


def teaching_order(target):
    """Sort local teaching modules before their dependents; collect Lake targets."""
    pending = set()
    seen = set()
    external = set()
    order = []

    def visit(module):
        if not module.startswith("SkolemPositivity."):
            external.add(module)
            return
        if module in pending:
            raise ValueError(f"Recursive teaching import: {module}")
        if module in seen:
            return
        pending.add(module)
        source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        for dependency in IMPORT.findall(source.read_text(encoding="utf-8")):
            visit(dependency)
        pending.remove(module)
        seen.add(module)
        order.append((module, source.relative_to(ROOT)))

    visit(target)
    return order, sorted(external)


def replay(target):
    order, external = teaching_order(target)
    # Lean core is already in the toolchain, not a local Lake target.
    build = [f"+{module}" for module in external if module != "Lean"]
    if build:
        subprocess.run(["lake", "build", *build], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="skolem-teaching-") as directory:
        for module, source in order:
            olean = Path(directory).joinpath(*module.split(".")).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {module}", flush=True)
            subprocess.run(
                ["lake", "env", "sh", "-c",
                 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"',
                 "lean", directory, *FLAGS, "-o", str(olean), str(source)],
                cwd=ROOT,
                check=True,
            )


if __name__ == "__main__":
    arguments = argparse.ArgumentParser(description=__doc__)
    passage = arguments.add_mutually_exclusive_group()
    passage.add_argument("--assembly", action="store_true", help="check the classification assembly")
    passage.add_argument("--decisions", action="store_true", help="check the finite decision procedures")
    passage.add_argument("--core", action="store_true", help="check the core with both arithmetic inputs explicit")
    arguments.add_argument(
        "--plan", action="store_true", help="list the teaching and library modules without building"
    )
    args = arguments.parse_args()
    if args.assembly:
        target = "SkolemPositivity.CheckClassificationAssembly"
    elif args.decisions:
        target = "SkolemPositivity.CheckDecisionsFromClassWindows"
    elif args.core:
        target = "SkolemPositivity.CheckCoreStatement"
    else:
        target = "SkolemPositivity.CheckPublishedStatement"
    if args.plan:
        order, external = teaching_order(target)
        print("Reading modules:", ", ".join(external))
        print("Teaching modules:", ", ".join(module for module, _ in order))
    else:
        replay(target)
