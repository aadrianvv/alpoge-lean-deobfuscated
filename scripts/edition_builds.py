"""Record successful Lean builds of the renamed library, including their dependencies."""
import argparse
import csv
from graphlib import TopologicalSorter
from hashlib import sha256
import re
import subprocess

from edition import Library, ROOT, require
import routes
from update_progress import bar

RECORDS = ROOT / "data/edition-builds.tsv"
BUILD_BAR = ROOT / ".github/edition-progress.svg"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def read():
    with RECORDS.open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    items = {row["module"]: row["inputs_sha256"] for row in rows}
    require(len(items) == len(rows), "Repeated module in data/edition-builds.tsv")
    return items


def fingerprints(library, graph, names):
    """Bind each module to its exact source, imported versions and pinned build configuration."""
    dependencies = {}
    todo = list(names)
    while todo:
        name = todo.pop()
        if name in dependencies:
            continue
        module = library.by_name[name]
        key = module.projects[0], module.original
        imports = [library.lookup(*child).reading for child in graph[key]]
        dependencies[name] = imports
        todo.extend(imports)

    base = sha256()
    for file in CONFIG:
        base.update(sha256((ROOT / file).read_bytes()).digest())
    result = {}
    for name in TopologicalSorter(dependencies).static_order():
        digest = base.copy()
        digest.update(name.encode() + b"\0")
        digest.update(sha256(library.by_name[name].path.read_bytes()).digest())
        for child in dependencies[name]:
            digest.update(bytes.fromhex(result[child]))
        result[name] = digest.hexdigest()
    return result


def current(library, graph, records):
    present = records.keys() & library.by_name.keys()
    fingerprints_now = fingerprints(library, graph, present)
    kept = {}
    for name, key in fingerprints_now.items():
        module = library.by_name[name]
        imports = graph[module.projects[0], module.original]
        if records.get(name) == key and all(library.lookup(*child).reading in kept for child in imports):
            kept[name] = key
    return kept


def summary(count, total):
    return (f"**Lean builds** · [{count:,} of {total:,} library modules]"
            f"(Edition/README.md#lean-build-records) compiled with their renamed imports ({count / total:.2%}). "
            "[See each proof](Edition/STATUS.md#proofs)")


def check(library, graph, readme):
    records = read()
    valid = current(library, graph, records)
    stale = records.keys() - valid.keys()
    require(not stale, f"{len(stale)} stale builds. Run python3 scripts/edition_builds.py --prune")
    require(summary(len(records), len(library.by_name)) in readme, "Refresh Lean build count in README.md")
    require(BUILD_BAR.read_text() == bar(len(records), len(library.by_name), "reading modules compiled"),
            "Refresh the build progress bar with python3 scripts/edition_builds.py --prune")
    return len(records)


def save(records, library, graph, sizes):
    total = len(library.by_name)
    file = ROOT / "README.md"
    text, matches = re.subn(r"^\*\*Lean builds\*\* · .+$", summary(len(records), total),
                            file.read_text(encoding="utf-8"), flags=re.M)
    require(matches == 1, "Expected one Lean builds line in README.md")
    with RECORDS.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("module", "inputs_sha256"))
        writer.writerows(sorted(records.items()))
    file.write_text(text, encoding="utf-8")
    BUILD_BAR.write_text(bar(len(records), total, "reading modules compiled"), encoding="utf-8")
    routes.STATUS.write_text(routes.status(library, graph, sizes, records), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--prune", action="store_true", help="drop stale records and refresh counts")
    action.add_argument("--build", nargs="+", metavar="MODULE", help="build and record reading modules")
    args = parser.parse_args()
    library = Library()
    graph, sizes = routes.inputs()
    valid = current(library, graph, read())
    if args.build:
        unknown = set(args.build) - library.by_name.keys()
        require(not unknown, f"Unknown reading modules {sorted(unknown)}")
        before = fingerprints(library, graph, args.build)
        for name in before:
            library.recover(library.by_name[name], graph)
        subprocess.run(["lake", "build", *("+" + name for name in args.build)], cwd=ROOT, check=True)
        require(before == fingerprints(library, graph, args.build), "Build inputs changed. Run the build again.")
        valid.update(before)
    save(valid, library, graph, sizes)
    print(summary(len(valid), len(library.by_name)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
