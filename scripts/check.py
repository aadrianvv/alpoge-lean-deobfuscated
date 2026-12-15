"""Check source references, import boundaries and draft counts from the repository root."""
import csv
from graphlib import CycleError, TopologicalSorter
import gzip
from pathlib import Path
import re

import check_abc
import check_local_lifts
import check_local_assembly
import check_mordell
import edition
import edition_builds
import routes
import verification
import verify_entry
import update_progress


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def check_count(text, label, expected, path):
    numbers = re.findall(r"([0-9][0-9,]*) " + re.escape(label), text)
    check(numbers == [f"{expected:,}"], f"{path}: expected {expected:,} {label}")


def rows(name):
    path = Path("data") / name
    with (gzip.open(path, "rt") if path.suffix == ".gz" else path.open()) as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def check_evidence(sources):
    drafts = {}
    for row in rows("name-evidence.tsv"):
        project, module = row["project"], row["module"]
        check(1 <= int(row["line"]) <= sources.get((project, module), 0),
              f"Invalid source in name evidence: {project} {module}")
        target = row["comparison"]
        n = int(row["comparisonLine"])
        if row["basis"] == "block":
            check(1 <= n <= sources.get((project, target), 0), f"Invalid block: {target}:{n}")
        else:
            if target not in drafts:
                drafts[target] = Path(target).read_text().splitlines()
            check(1 <= n <= len(drafts[target]) and row["suggestion"] in drafts[target][n - 1],
                  f"Update name evidence for {row['original']} at {target}:{n}")


def check_entries(sources, library, graph):
    targets = set()
    for row in rows("targets.tsv"):
        key = row["project"], "Statements." + row["wrapper"].removesuffix(".lean")
        check(key not in targets, f"Duplicate target {key}")
        targets.add(key)
    wrappers = {key for key in sources if key[1].startswith("Statements.") and "Proved" in key[1]}
    check(targets == wrappers, f"Target inventory mismatch: {sorted(targets ^ wrappers)}")

    entries = set()
    for path in Path("EntryPoints").glob("*/*.lean"):
        text = path.read_text()
        matches = re.findall(r"^Source · (\S+) · (\S+) · lines 1–(\d+)$", text, re.M)
        check(len(matches) == 1, f"{path}: expected one source marker")
        project, module, end = matches[0]
        key = project, module
        check(project == path.parent.name and key in targets, f"{path}: unknown target {key}")
        check(module.replace("Proved", "") == "Statements." + path.stem, f"{path}: wrong target {module}")
        check(key not in entries, f"{path}: duplicate draft for {key}")
        check(int(end) == sources[key], f"{path}: source ends on line {sources[key]}")
        expected = [library.lookup(*dep).reading for dep in graph[key]]
        imports = [name.decode() for _, name in edition.IMPORT.findall(text.encode())]
        check(imports == expected, f"{path}: use the exact reading imports for {project} {module}")
        check(not edition.CODE.search(text.encode()), f"{path}: coded declaration name")
        entries.add(key)
    check(entries == targets, f"Missing entry drafts: {sorted(targets - entries)}")
    return len(entries)


def check_imports(sources):
    graph = {}
    for row in rows("rational-abc-imports.tsv"):
        module = row["module"]
        check(module not in graph, f"Duplicate module {module}")
        check(sources.get(("project-11", module)) == int(row["newlines"]), f"Check {module} in inventory")
        graph[module] = set(row["projectImports"].split()) - {"-"}
    upstream = set(graph)
    files = [Path("RationalAbc.lean"), *Path("RationalAbc").rglob("*.lean"), *Path("Integration").rglob("*.lean")]
    for path in files:
        module = ".".join(path.with_suffix("").parts)
        text = path.read_text()
        for source, a, b in re.findall(r"Project 11 · (\S+) · lines (\d+)–(\d+)", text):
            limit = sources.get(("project-11", source), 0)
            check(1 <= int(a) <= int(b) <= limit, f"{path}: invalid source range {source} {a}–{b}")
        imports = re.findall(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)", text, re.M)
        graph[module] = {m for m in imports if m.split(".")[0] != "Mathlib"}
        if module.startswith("RationalAbc"):
            check(all(m.split(".")[0] == "RationalAbc" for m in graph[module]), f"{path}: non-standalone import")

    for module, deps in graph.items():
        check(deps <= graph.keys(), f"{module}: missing imports {sorted(deps - graph.keys())}")
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as error:
        raise SystemExit("Import cycle: " + " -> ".join(error.args[1])) from None
    reachable = set()
    pending = ["RationalAbc"]
    while pending:
        module = pending.pop()
        if module not in reachable:
            reachable.add(module)
            pending.extend(graph[module])
    orphans = {m for m in graph if m.startswith("RationalAbc.")} - reachable
    check(not orphans, f"Modules omitted from the standalone build: {sorted(orphans)}")
    pending = [m for m in graph if m.startswith("Integration.")]
    seen = set()
    while pending:
        module = pending.pop()
        if module not in seen:
            seen.add(module)
            pending.extend(graph[module])
    forbidden = seen & {"P.M51623", "Statements.AbcInequalityRationalsProved"}
    check(not forbidden, f"Integration reaches original proof: {sorted(forbidden)}")
    return len(seen & upstream)


def check_reading_bindings(library):
    """A reversible rename can still misbind a named argument or a projection (#45)."""
    def name(module, line, code, index=0):
        source = library.lookup("project-11", "P.M" + module)
        _, rows = library.reading_lines(source, line)
        local = dict(source.aliases)
        names = [word for word in edition.WORD.findall(b"\n".join(rows))
                 if local.get(word, library.inverse.get(word)) == code]
        check(index < len(names), f"P.M{module}:{line}: missing occurrence {index + 1} of {code!r}")
        return names[index]

    # The argument label must match the binder. The expression to its right
    # may have the same original spelling but a different local reading.
    for code, binder, use in [
        (b"w253276", ("63457", 20), ("31428", 37)),
        (b"w161820", ("13608", 40), ("31428", 44)),
        (b"w426217", ("92157", 62), ("12880", 218)),
        (b"w028171", ("59505", 115), ("37829", 47)),
    ]:
        check(name(*binder, code) == name(*use, code),
              f"P.M{use[0]}:{use[1]}: reading of {code!r} differs from P.M{binder[0]}:{binder[1]}")
    check(name("59505", 115, b"w028171") != b"translate_translate",
          "P.M59505:115: translate_translate collides with an imported declaration")

    # Named arguments can use the same source spelling as a different local
    # on the right. Check the label itself using original line coordinates.
    def argument_names(project, module, line, code, *, label=False):
        source = library.lookup(project, module)
        _, lines = library.reading_lines(source, int(line))
        text = b"\n".join(lines)
        names = re.findall(rb"\(\s*([a-zA-Z_][a-zA-Z_0-9]*)\s*:=", text) if label else edition.WORD.findall(text)
        local = dict(source.aliases)
        return {word for word in names if local.get(word, library.inverse.get(word)) == code}

    # The premise bounds 100 (card B + 1) ε. The local lemma drops
    # the cardinality factor and proves ε ≤ 1 / 100.
    for project, uses in [
        ("project-11", (52, 95, 104)),
        ("project-zilber-pink", (60, 118, 137)),
    ]:
        scaled = argument_names(project, "P.M31764", 45, b"w421817")
        for line in uses:
            check(scaled and scaled == argument_names(project, "P.M06566", line, b"w421817"),
                  f"{project} P.M06566:{line} needs the cardinality factor")

    # P.M23717 assigns a field using a private lemma with the same
    # archive spelling. Check both sides of the assignment in order.
    for project, lemma, assignment in [
        ("project-11", 166, 197),
        ("project-zeros", 198, 229),
        ("project-zilber-pink", 198, 229),
    ]:
        field = argument_names(project, "P.M30832", 70, b"w871252")
        proof = argument_names(project, "P.M23717", lemma, b"w871252")
        module = library.lookup(project, "P.M23717")
        _, lines = library.reading_lines(module, assignment)
        left, _, right = b" ".join(lines).partition(b":=")
        check(len(field) == len(proof) == 1 and left.split()[:1] == list(field)
              and proof <= set(edition.WORD.findall(right)),
              f"{project} P.M23717:{assignment} should use the cofinite pairing field and its proof")

    # P.M41081 uses the same suffix for a lemma on lifts and a
    # permutation of the first coordinate of a uniform pair.
    for project, provider_line, uses in [
        ("project-11", 27, (94, 95)),
        ("project-zeros", 41, (107,)),
        ("project-zilber-pink", 41, (107,)),
    ]:
        pair = argument_names(project, "P.M26091", provider_line, b"w381272")
        for line in uses:
            check(pair and pair == argument_names(project, "P.M41081", line, b"w381272"),
                  f"{project} P.M41081:{line} should use the uniform-pair lemma")

    for row in rows("argument-bindings.tsv"):
        caller, provider = row["caller"], row["provider"]
        code = row["argument"].encode()
        for project in row["projects"].split():
            labels = argument_names(project, caller, row["call_line"], code, label=True)
            binders = argument_names(project, provider, row["binder_line"], code)
            check(labels and labels <= binders,
                  f"{project} {caller}:{row['call_line']}: {code!r} label {labels} "
                  f"does not match {provider}:{row['binder_line']} {binders}")

    # The binder is in scope in the later rewrite, but not in its own type.
    code = b"w281695"
    check(name("94947", 96, code, 1) == name("94947", 96, code, 2) == name("08252", 20, code),
          "P.M94947:96 must use the interpolation function twice in the type")
    check(name("94947", 96, code) == name("94947", 102, code) != name("08252", 20, code),
          "P.M94947:102 must rewrite with the local equality")

    # A renamed invariant vector depends on a specified finite set. Only the
    # globally fixed vectors in the two earlier uses have empty support.
    support = b"w658189"
    check(name("62551", 121, support) == name("28661", 156, support),
          "P.M62551:121 must use the invariant vector lemma from P.M28661:156")
    check(name("62551", 62, support) == name("62551", 65, support) == name("62551", 68, support),
          "P.M62551: the globally fixed vector uses the private empty-support lemma")

    # The extremal point's private witness uses a different theorem on an
    # opposite family. Both source declarations have the same final component.
    for project, provider, call, private, uses in [
        ("project-11", 97, 185, 183, (192, 244, 245)),
        ("project-zeros", 117, 254, 251, (270, 352, 353)),
    ]:
        def witness(module, line):
            return argument_names(project, module, line, b"w686374")

        imported = witness("P.M79506", provider)
        local = witness("P.M99512", private)
        check(imported and imported == witness("P.M99512", call),
              f"{project} P.M99512:{call} must call the opposite family witness in P.M79506:{provider}")
        check(local and all(witness("P.M99512", line) == local for line in uses),
              f"{project} P.M99512 must use its own extremal point witness")

    # Line 163 defines the public lemma and uses the private lemma in its proof.
    def limit(line, index=0):
        return name("65106", line, b"v840176", index)

    check(limit(148) == limit(157) == limit(163, 1) and limit(163) == limit(207),
          "P.M65106: inconsistent projections for the two running mean limits")


def main():
    sources = {}
    hashes = {}
    for row in rows("source-files.tsv.gz"):
        key = row["project"], row["module"]
        check(key not in sources, f"Duplicate source path {key}")
        sources[key] = int(row["lines"])
        if key[0] == "project-11":
            hashes[key] = row["sha256"]
    check_evidence(sources)
    upstream = check_imports(sources)
    readme = Path("README.md").read_text()
    check_count(readme, "upstream modules", upstream, "README.md")
    library = edition.Library()
    graph, sizes = routes.inputs()
    library.verify(graph)
    check_reading_bindings(library)

    def source(module):
        return library.recover(library.lookup("project-11", module)).decode()

    pairs = check_abc.declaration_pairs(source)
    elimination = check_abc.checked_pairs(source, "elimination.tsv")
    projections = check_abc.checked_pairs(
        source, "coefficient-projections.tsv", check_local_lifts.PROJECTION_MODULES
    )
    arithmetic = check_abc.checked_pairs(
        source, "mordell-arithmetic.tsv", check_mordell.ARITHMETIC_MODULES
    )
    print(f"Checked {len(arithmetic)} plane-curve arithmetic pairs")
    local_bounds = check_local_lifts.bound_pairs(source)
    print(f"Checked {len(local_bounds)} local bound pairs")
    grid_lifts = check_local_lifts.grid_lift_pairs(source)
    print(f"Checked {len(grid_lifts)} grid lift pairs")
    cell_pairs = check_local_lifts.cell_representation_pairs(source)
    print(f"Checked {len(cell_pairs)} cell representation pairs")
    check_local_assembly.check_sources(source)
    print(f"Checked {len(projections)} coefficient projection pairs")
    print(f"Checked {len(pairs)} complete-module pairs and {len(elimination)} elimination pairs")
    check_count(readme, f"declarations in {len(check_abc.WEIGHT_MODULES)} project 11 modules",
                len(pairs), "README.md")
    check(routes.status(library, graph, sizes, edition_builds.read()) == routes.STATUS.read_text(),
          "Update proof coverage with python3 scripts/routes.py --update")
    recovered = len(library.by_source)
    check(f"{recovered:,} of {len(sources):,} original paths" in readme, "Update path coverage in README.md")
    check_count(readme, "reading modules", len(library.by_name), "README.md")
    check_count(readme, "proposed names", len(library.inverse), "README.md")
    entries = check_entries(sources, library, graph)
    verify_entry.check_catalog(library)
    compiled = edition_builds.check(library, graph, readme)
    print(f"Checked build records for {compiled} renamed modules")
    progress = Path("PROGRESS.md").read_text()
    modules = re.findall(r"^\| ([PQR]\.M\d+) \| (.+) \|$", progress, re.M)
    check(len({m for m, _ in modules}) == len(modules), "Duplicate source in PROGRESS.md")
    for module, cell in modules:
        links = re.findall(r"\]\(([^)]+\.lean)\)", cell)
        check(("project-11", module) in sources, f"PROGRESS.md: unknown source {module}")
        check(links and all(Path(p).is_file() for p in links), f"PROGRESS.md: missing draft for {module}")
    total = entries + len(modules)
    checked = verification.check_records(hashes, dict(modules))
    marked = {m for m, cell in modules if "[Checked](VERIFICATION.md" in cell}
    check(marked == checked, "PROGRESS.md: checked markers differ from the verification records")
    targets = verify_entry.catalog()
    entry_checks = verify_entry.check_records(library, edition_builds.read())
    results = Path("EntryPoints/README.md").read_text().partition("## Results\n\n")[2]
    check(results == update_progress.entry_table(targets, entry_checks),
          "Refresh entry results with python3 scripts/update_progress.py")
    check(update_progress.entry_summary(targets, entry_checks) in readme,
          "Refresh entry counts with python3 scripts/update_progress.py")
    verified = len(checked) + len(entry_checks)
    check(update_progress.BAR.read_text() == update_progress.bar(verified, total),
          "Refresh the teaching progress bar with python3 scripts/update_progress.py")
    pending = total - verified
    for name, text in [("README.md", readme), ("PROGRESS.md", progress)]:
        check_count(text, "whole-file translations", total, name)
        check_count(text, "checked translations", verified, name)
        check_count(text, "drafts remaining", pending, name)
    print(f"{len(sources):,} sources, {entries} entries, {total} whole-file translations, "
          f"{verified} checked, {pending} drafts remaining, {upstream:,} upstream modules")


if __name__ == "__main__":
    main()
