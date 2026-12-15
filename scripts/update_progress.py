"""Refresh the teaching progress bar, counts and review links from the verification ledger."""
from pathlib import Path
import re

import verification

BAR = Path(".github/teaching-progress.svg")


def bar(checked, total, description="whole-file teaching translations checked"):
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="540" height="18" viewBox="0 0 540 18" role="img" aria-labelledby="label">
  <title id="label">{checked} of {total} {description} ({checked / total:.1%})</title>
  <rect width="540" height="16" y="1" rx="4" fill="#94a3b8" opacity=".3"/>
  <rect width="{540 * checked / total:.3f}" height="16" y="1" rx="3" fill="#168580"/>
</svg>
"""


def entry_table(targets, checks):
    rows = ["| Published target | Project | Original module | Verification |",
            "| --- | --- | --- | --- |"]
    for key, target in sorted(targets.items(), key=lambda pair: pair[1].entry):
        original, _ = target.source()
        link = f"[{target.claim}]({target.project}/{target.entry}.lean)"
        status = "**Checked** · " + checks[key][1] if key in checks else "Draft"
        rows.append(f"| {link} | {target.project} | `{original}` | {status} |")
    return "\n".join(rows) + "\n"


def entry_summary(targets, checks):
    by_statement = {}
    for key, target in targets.items():
        by_statement.setdefault(target.statement, set()).add(key)
    complete = sum(parts <= checks.keys() for parts in by_statement.values())
    return (f"**Entry checks** · [{len(checks)} of {len(targets)} entries](EntryPoints/README.md#results)"
            f" checked against the published claims in Lean. All parts checked for {complete} of {len(by_statement)} statements.")


def main():
    import verify_entry
    targets = verify_entry.catalog()
    checks = verify_entry.records()
    entries = Path("EntryPoints/README.md")
    intro, separator, _ = entries.read_text().partition("## Results\n")
    if not separator:
        raise SystemExit("Missing entry results heading")
    entries.write_text(intro + separator + "\n" + entry_table(targets, checks))
    notes = Path("VERIFICATION.md").read_text()
    sections = {}
    for title, body in re.findall(r"^## (.+?)\n(.*?)(?=^## |\Z)", notes, re.M | re.S):
        for module in re.findall(r"^\| ([PQR]\.M\d+) \|", body, re.M):
            sections[module] = re.sub(r"[^a-z0-9 ]", "", title.lower()).replace(" ", "-")
    checked = {row["module"] for row in verification.rows(verification.RECORDS)}
    if checked != sections.keys():
        raise SystemExit("Review notes and data/checked.tsv disagree")

    def mark(match):
        module, links = match.groups()
        links = links.split(" · [Checked](VERIFICATION.md")[0]
        if module in checked:
            links += f" · [Checked](VERIFICATION.md#{sections[module]})"
        return f"| {module} | {links} |"

    path = Path("PROGRESS.md")
    progress, count = re.subn(r"^\| ([PQR]\.M\d+) \| (.+) \|$", mark, path.read_text(), flags=re.M)
    progress = re.sub(r"\*\*[\d,]+\*\* project 11 files", f"**{count:,}** project 11 files", progress)
    total = count + len(targets)
    verified = len(checked) + len(checks)
    for file, text in [(path, progress), (Path("README.md"), Path("README.md").read_text())]:
        if file.name == "README.md":
            text = re.sub(r"^\*\*Entry checks\*\* · .+$", entry_summary(targets, checks), text, flags=re.M)
        for label, value in [("whole-file translations", total), ("checked translations", verified),
                             ("drafts remaining", total - verified)]:
            text = re.sub(r"[\d,]+ " + label, f"{value:,} {label}", text)
        file.write_text(text)
    BAR.write_text(bar(verified, total))


if __name__ == "__main__":
    main()
