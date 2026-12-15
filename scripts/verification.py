"""Replay entire teaching modules and bind the results to the reviewed files."""
import argparse
from collections import defaultdict
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import check_abc
import check_local_geometry
import check_geometry_support
import check_measured_completion
import check_filtrations
import check_cone_definitions
import check_geodesic_inequalities
import check_geodesic_means
import check_geodesic_orbits
import check_geodesic_estimates
import check_cone_pairing
import check_filtration_cone
import check_filtration_operations
import check_witt_lift_data
import check_filtration_indicators
import check_filtration_opposition
import check_lattice_ultraproduct
import check_filtration_identities
import check_filtration_approximation
import check_cell_measures
import check_gaussian_grid_lifts
import check_grid_coefficients
import check_moments_embedding
import check_relative
import check_relative_duality
import check_relative_kernel
import check_relative_projections
import check_tensor_span
import check_trace_cells
import check_trace_grid
import check_trace_limits
import check_trace_operators
import check_trace_polynomials
import check_trace_products
import check_valued_subspaces
import check_vector_translations
import check_pointed_shifts
import check_witt_character
import check_cell_filtrations
import check_forward_grid
import check_grid_blocks
import check_grid_realization
import check_grid_tensor
import check_strip_grid
import check_uniform_grid
import check_weight_supports
import check_witt_descent
import check_residue_evaluation
import check_gaussian_combinations
import check_joint_cells
import check_character_factorization
import check_character_lift
import check_character_reversal
import check_dual_dimensions
import check_quotient_metric
import check_filtration_bounds
import check_residue_selectors
import check_gaussian_couplings
import check_character_duality
import check_pointed_action
import check_scale_comparison
import check_threshold_construction
import check_combine_bounds
import check_estimate_assembly
import check_local_estimate_proof
import check_slot_polynomial
import check_slot_products
import check_gaussian_cuts
import check_trace_interval
import check_grid_assembly
import check_slot_motion
import check_slot_series
import check_prime_costs
import check_slot_expansion
import check_filtration_cuts
import check_spectral_cells
import check_standalone_local
import check_mordell
import check_classgroups
import check_roth
import check_subspace
import check_subspace_branches
import check_reductions
import check_elimination
import check_recursive
import check_selection
import check_uniform
from check_abc import ROOT

RECORDS = ROOT / "data/checked.tsv"
FIELDS = ("suite", "module", "declarations", "values", "sha256")
ABC_SUITES = (
    check_filtrations.SUITES
    | check_measured_completion.SUITES
    | check_geometry_support.SUITES
    | check_local_geometry.SUITES
    | check_standalone_local.SUITES
    | check_reductions.SUITES
    | check_recursive.SUITES
    | check_elimination.SUITES
    | check_selection.SUITES
    | check_uniform.SUITES
    | check_cone_definitions.SUITES
    | check_geodesic_inequalities.SUITES
    | check_geodesic_means.SUITES
    | check_geodesic_orbits.SUITES
    | check_geodesic_estimates.SUITES
    | check_cone_pairing.SUITES
    | check_filtration_cone.SUITES
    | check_filtration_operations.SUITES
    | check_witt_lift_data.SUITES
    | check_filtration_indicators.SUITES
    | check_filtration_opposition.SUITES
    | check_lattice_ultraproduct.SUITES
    | check_filtration_identities.SUITES
    | check_filtration_approximation.SUITES
    | check_cell_measures.SUITES
    | check_gaussian_grid_lifts.SUITES
    | check_grid_coefficients.SUITES
    | check_moments_embedding.SUITES
    | check_relative.SUITES
    | check_relative_duality.SUITES
    | check_relative_kernel.SUITES
    | check_relative_projections.SUITES
    | check_tensor_span.SUITES
    | check_trace_cells.SUITES
    | check_trace_grid.SUITES
    | check_trace_limits.SUITES
    | check_trace_operators.SUITES
    | check_trace_polynomials.SUITES
    | check_trace_products.SUITES
    | check_valued_subspaces.SUITES
    | check_vector_translations.SUITES
    | check_pointed_shifts.SUITES
    | check_witt_character.SUITES
    | check_cell_filtrations.SUITES
    | check_forward_grid.SUITES
    | check_grid_blocks.SUITES
    | check_grid_realization.SUITES
    | check_grid_tensor.SUITES
    | check_strip_grid.SUITES
    | check_uniform_grid.SUITES
    | check_weight_supports.SUITES
    | check_witt_descent.SUITES
    | check_residue_evaluation.SUITES
    | check_gaussian_combinations.SUITES
    | check_joint_cells.SUITES
    | check_character_factorization.SUITES
    | check_character_lift.SUITES
    | check_character_reversal.SUITES
    | check_dual_dimensions.SUITES
    | check_quotient_metric.SUITES
    | check_filtration_bounds.SUITES
    | check_residue_selectors.SUITES
    | check_gaussian_couplings.SUITES
    | check_character_duality.SUITES
    | check_pointed_action.SUITES
    | check_scale_comparison.SUITES
    | check_threshold_construction.SUITES
    | check_combine_bounds.SUITES
    | check_estimate_assembly.SUITES
    | check_local_estimate_proof.SUITES
    | check_slot_polynomial.SUITES
    | check_slot_products.SUITES
    | check_gaussian_cuts.SUITES
    | check_trace_interval.SUITES
    | check_grid_assembly.SUITES
    | check_slot_motion.SUITES
    | check_slot_series.SUITES
    | check_prime_costs.SUITES
    | check_slot_expansion.SUITES
    | check_filtration_cuts.SUITES
    | check_spectral_cells.SUITES
)
SUITES = ("classgroups", "mordell-arithmetic", "mordell-geometry", "weighted-count", "effective-roth", "effective-subspace", *check_subspace_branches.SUITES, *ABC_SUITES)
# Replaying a lemma may require definitions from other files. Those
# supporting declarations do not earn additional whole-module credit.
HELPERS = {
    "abc-removal": "abc-removal-predicates",
    "abc-endpoints": "abc-endpoint-definitions",
    "abc-polynomial": "abc-polynomial-definitions",
    "abc-witt-support": "abc-witt-predicates",
    "abc-grid": "abc-grid-predicates",
    "abc-level": "abc-level-predicates",
}

# The comparison replays types and values, including private declarations.
# Separately check every translated name for dependencies such as sorryAx.
AUDIT = """
open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let priv := env.constants.fold (init := ({} : NameMap Name)) (fun r n _ =>
    if let some n' := privateToUserName? n then r.insert n' n else r)
  let names : Array Name := #[NAMES]
  for name in names do
    let decl := (priv.find? name).getD name
    let _ ← getConstInfo decl
    let axs ← collectAxioms decl
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{name} depends on unexpected axioms {unexpected}"
  logInfo m!"Audited all {names.size} translated declarations"
"""


def rows(file):
    with file.open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def groups(suite):
    by_module = defaultdict(list)
    for row in rows(ROOT / f"data/{suite}.tsv"):
        by_module[row["source_module"]].append(row)
    return by_module


def reading_files(mapped):
    """Include imported local proofs, even when a declaration moved to a helper file."""
    files = {row["reading_file"] for row in mapped}
    todo = list(files)
    while todo:
        text = (ROOT / todo.pop()).read_text(encoding="utf-8")
        for module in re.findall(r"^import ([\w.]+)", text, re.M):
            path = module.replace(".", "/") + ".lean"
            if path not in files and (ROOT / path).is_file():
                files.add(path)
                todo.append(path)
    return files


def fingerprint(source_hash, mapped, note):
    """Changes to the code, mapping, review or pinned dependencies need a fresh replay."""
    digest = sha256()
    for item in [source_hash, note, *("\t".join(row.values()) for row in mapped)]:
        digest.update(item.encode() + b"\0")
    files = {"lean-toolchain", "lake-manifest.json"} | reading_files(mapped)
    for path in sorted(files):
        digest.update(path.encode() + b"\0" + sha256((ROOT / path).read_bytes()).digest())
    return digest.hexdigest()


def record(suite, module, mapped, source_hash, note):
    return dict(suite=suite, module=module, declarations=str(len(mapped)),
                values=str(sum(r["kind"] in {"def", "abbrev", "instance"} for r in mapped)),
                sha256=fingerprint(source_hash, mapped, note))


def reviews():
    text = (ROOT / "VERIFICATION.md").read_text(encoding="utf-8")
    entries = re.findall(r"^\| ([PQR]\.M\d+) \| (.+) \|$", text, re.M)
    if len(dict(entries)) != len(entries):
        raise SystemExit("Repeated review in VERIFICATION.md")
    return dict(entries)


def check_records(sources, whole_modules):
    """Check recorded evidence without claiming to run Lean in source-only CI."""
    notes = reviews()
    tables = {suite: groups(suite) for suite in SUITES}
    seen = set()
    for actual in rows(RECORDS):
        suite, module = actual["suite"], actual["module"]
        if module in seen or module not in whole_modules or module not in notes:
            raise SystemExit(f"Expected one whole-module review for {module}")
        if suite not in tables or module not in tables[suite]:
            raise SystemExit(f"No comparison table for {suite} {module}")
        mapped = tables[suite][module]
        if any(r["reading_file"].startswith("Integration/") for r in mapped):
            raise SystemExit(f"{module} requires an integration build before promotion")
        expected = record(suite, module, mapped, sources["project-11", module], notes[module])
        if actual != expected:
            raise SystemExit(f"Stale verification for {module}. Review it and replay {suite}.")
        seen.add(module)
    if seen != notes.keys():
        raise SystemExit("Review notes and data/checked.tsv disagree")
    return seen


def replay(suite, directory, write):
    table = groups(suite)
    notes = reviews()
    if suite == "mordell-arithmetic":
        imports = sorted({r["reading_file"][:-5].replace("/", ".")
                          for mapped in table.values() for r in mapped})
        code = "\n".join("import " + target for target in imports + ["Lean"]) + "\n"
        code += check_mordell.arithmetic_comparisons(directory)
    elif suite == "classgroups":
        imports = ["ClassGroupsAndFields"]
        code = "import ClassGroupsAndFields\nimport Lean\n" + check_classgroups.AUDIT
        code += check_classgroups.comparisons(directory)
    elif suite == "mordell-geometry":
        # Import only the mapped geometry files. Other Mordell modules
        # also have private lemmas named val_aeval_le_one.
        imports = sorted({r["reading_file"][:-5].replace("/", ".")
                          for mapped in table.values() for r in mapped})
        code = "\n".join("import " + m for m in imports + ["Lean", "Mathlib.Computability.Partrec"])
        code += "\n" + check_mordell.whole_geometry(directory)
    elif suite in check_subspace_branches.SUITES:
        imports = ["EffectiveSubspace"]
        code = check_subspace_branches.replay(suite, directory, table)
    elif suite == "effective-subspace":
        imports = ["EffectiveSubspace"]
        code = check_subspace.whole_modules(directory, table)
    elif suite == "effective-roth":
        imports = ["EffectiveRoth"]
        code = check_roth.whole_modules(directory, table)
    elif suite == "weighted-count":
        imports = ["RationalAbc"]
        code = check_abc.all_weights(directory)
    else:
        code = ABC_SUITES[suite](directory)
        if not code.startswith("import "):
            files = {r["reading_file"] for mapped in table.values() for r in mapped}
            if suite in HELPERS:
                for mapped in groups(HELPERS[suite]).values():
                    files.update(r["reading_file"] for r in mapped)
            modules = [path[:-5].replace("/", ".") for path in sorted(files)]
            code = "".join("import " + m + "\n" for m in modules + ["Lean"]) + code
        imports = re.findall(r"^import (RationalAbc[\w.]*)$", code, re.M)
    names = [r["reading_name"] for mapped in table.values() for r in mapped]
    if suite in HELPERS:
        for mapped in groups(HELPERS[suite]).values():
            names.extend(r["reading_name"] for r in mapped if r["reading_name"] not in names)
    code += AUDIT.replace("NAMES", ",\n    ".join("`" + name for name in names))
    original = check_roth.original if suite == "effective-roth" else check_mordell.original
    result = [record(suite, m, mapped, sha256(original(directory, m).encode()).hexdigest(), notes[m])
              for m, mapped in table.items() if m in notes
              # Some source modules now have separate standalone suites.
              # Their integration wrappers remain part of weighted-count,
              # but do not qualify for a second record under that suite.
              and not any(r["reading_file"].startswith("Integration/") for r in mapped)]
    subprocess.run(["lake", "build", *imports], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)
    if write:
        keep = [row for row in rows(RECORDS) if row["suite"] != suite] if RECORDS.exists() else []
        with RECORDS.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, FIELDS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(sorted(keep + result, key=lambda row: row["module"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=SUITES)
    parser.add_argument("directory", type=Path, help="path to the original project 11 archives")
    parser.add_argument("--record", action="store_true", help="update evidence for the modules with review notes")
    args = parser.parse_args()
    replay(args.suite, args.directory, args.record)
