"""Trace source imports, calculate draft coverage, and update the library's status."""
import argparse
from collections import Counter, deque
import csv
import gzip

from edition import Library, ROOT, require

STATUS = ROOT / "Edition" / "STATUS.md"


def inputs():
    graph, sizes = {}, {}
    with gzip.open(ROOT / "data/source-files.tsv.gz", "rt") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["project"], row["module"]
            graph[key] = tuple((key[0], m) for m in row["imports"].split())
            sizes[key] = int(row["lines"])
    return graph, sizes


def walk(graph, start):
    """A shortest path to each imported file, represented by parent pointers."""
    require(start in graph, f"Unknown source {start}")
    parents = {start: None}
    queue = deque([start])
    while queue:
        key = queue.popleft()
        for child in graph[key]:
            require(child in graph, f"Missing import {child} in {key}")
            if child not in parents:
                parents[child] = key
                queue.append(child)
    return parents


def route(graph, project, source, destination):
    parents = walk(graph, (project, source))
    key = project, destination
    require(key in parents, f"No import path from {source} to {destination} in {project}")
    result = []
    while key is not None:
        result.append(key)
        key = parents[key]
    return result[::-1]


def targets():
    with (ROOT / "data/targets.tsv").open() as stream:
        yield from sorted(csv.DictReader(stream, delimiter="\t"), key=lambda r: r["wrapper"])


def status(library, graph, sizes, builds):
    ready = library.by_source
    projects = Counter(p for p, m in graph)
    represented = Counter(p for p, m in ready)
    paths, reached = [], set()
    totals, done = Counter(), Counter()
    for row in targets():
        project = row["project"]
        wrapper = row["wrapper"].removesuffix(".lean")
        statement, _, part = wrapper.partition("Proved")
        key = project, "Statements." + wrapper
        modules = walk(graph, key)
        reached.update(modules)
        require(len(modules) == int(row["reachableModules"]), f"Import count mismatch for {key}")
        require(sum(sizes[k] for k in modules) == int(row["newlines"]), f"Line count mismatch for {key}")
        covered = sum(k in ready for k in modules)
        compiled = sum(k in ready and ready[k].reading in builds for k in modules)
        available = key in ready
        require(available == (covered == len(modules)), f"Incomplete import tree for {key}")
        totals[statement] += 1
        done[statement] += int(available)
        path = ready[key].path.relative_to(STATUS.parent) if available else None
        label = statement + (f" · {part}" if part else "")
        guide = "ERH" if statement == "ExtendedRiemannHypothesis" else statement
        if statement == "AbcInequalityRationals":
            label = f"[{label}](../RATIONAL_ABC.md)"
        elif (ROOT / "Guides" / (guide + ".md")).is_file():
            label = f"[{label}](../Guides/{guide}.md)"
        link = f"[Read Lean]({path})" if available else "In progress"
        paths.append(f"| {label} | {project} | {covered:,} / {len(modules):,} | {compiled:,} / {len(modules):,} | {link} |")
    complete = sum(done[k] == v for k, v in totals.items())
    project_rows = [
        f"| {p} | {represented[p]:,} | {projects[p]:,} | {represented[p] / projects[p]:.2%} |"
        for p in sorted(projects)
    ]
    return f"""# Coverage by proof and project · WIP

The library covers every import for **{complete} of {len(totals)} statements** and **{sum(done.values())} of {sum(totals.values())} entry points**.
The [verification script](../scripts/edition.py) checks recovery of the original files. Lean checking and mathematical review remain separate.

## Proofs

Each row includes the wrapper and its entire import tree. **Paths covered** counts files that recover the original bytes.
**Lean builds** counts [successful compilations](README.md#lean-build-records) with those exact imports. The same module can occur in many rows.
The [entry checks](../EntryPoints/README.md#checking-an-entry) compare conclusions with published statements separately.
A statement split across several projects needs every part. Follow a statement link for the mathematical walkthrough.

| Statement and part | Project | Paths covered | Lean builds | Library draft |
| --- | --- | ---: | ---: | --- |
""" + "\n".join(paths) + f"""

## All archived files

The entry points together reach {len(reached):,} paths. The other {len(graph) - len(reached):,} paths include project roots and helpers.
Here each project path counts once, including unchanged statement files.

| Project | Paths covered | Archived paths | Coverage |
| --- | ---: | ---: | ---: |
""" + "\n".join(project_rows) + f"""
| **All** | **{len(ready):,}** | **{len(graph):,}** | **{len(ready) / len(graph):.2%}** |

[How the library works](README.md) · [Teaching drafts and contribution opportunities](../PROGRESS.md)
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group(required=True)
    flags.add_argument("--path", nargs=3, metavar=("PROJECT", "FROM", "TO"),
                       help="find a shortest import path between original modules")
    flags.add_argument("--update", action="store_true", help="update the proof coverage table")
    args = parser.parse_args()
    library = Library()
    graph, sizes = inputs()
    try:
        if args.path:
            for key in route(graph, *args.path):
                module = library.by_source.get(key)
                print(key[1], module.path.relative_to(ROOT) if module else "(pending)", sep="\t")
        else:
            import edition_builds
            STATUS.write_text(status(library, graph, sizes, edition_builds.read()))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
