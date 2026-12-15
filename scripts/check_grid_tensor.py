"""Compare the complete grid, tensor and quotient construction on the shared valued space."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped, validate_model
from check_relative import NAMES as RELATIVE_NAMES
from check_relative_kernel import KERNEL_NAMES
from check_relative_projections import PROJECTION_NAMES
from check_tensor_span import NAMES as SPAN_NAMES
from check_trace_cells import TRACE_NAMES
from check_trace_operators import ACTION_NAMES, SPACE_NAMES

TABLE = "abc-grid-tensor"
MODULE = "P.M32817"
FILE = "RationalAbc/LocalEstimate/GridTensor.lean"
PROVIDERS = {
    "GeometryModel": (17, 28),
    "RelativeModel": (31, 92),
    "RelativeShifts": (93, 97),
    "RelativeStable": (98, 124),
    "GridTensor": (126, 162),
    "TraceModel": (163, 186),
}
NAMES = {
    "w141846": "TensorConstruction", "w398461": "exists_tensorSubspace",
    "w668941": "tensorSubspace", "w330258": "coe_tensorSubspace",
    "w599750": "tensorSubspace_le_iff", "w338369": "tensorSubspace_sup",
    "w033400": "tensorSubspace_inf", "w425310": "length_tensorSubspace",
}


def grid_names(directory):
    names = validate_model(directory)
    if names["w775305"] != "orthogonal":
        raise ValueError("Check the GridProjections.orthogonal field")
    return (names | RELATIVE_NAMES | KERNEL_NAMES | PROJECTION_NAMES | SPACE_NAMES |
            ACTION_NAMES | SPAN_NAMES | NAMES |
            {k: TRACE_NAMES[k] for k in ("w743428", "w462466")})


def source_rows(code, names):
    targets = {}
    for module in PROVIDERS:
        file = f"RationalAbc/LocalEstimate/{module}.lean"
        text = (ROOT / file).read_text(encoding="utf-8")
        if file != FILE:
            start = text.index("-- Project 11 · " + MODULE)
            stop = text.find("-- Project 11 · ", start + 1)
            text = (f"namespace {READING}" + "\n" * text[:start].count("\n") +
                    text[start:stop if stop != -1 else None])
        for line, item in index(file, text).items():
            if item in targets:
                # RelativeStable needs four private lemmas already in
                # RelativeModel. Both files carry the same translated text.
                first, _ = targets[item]
                if (module != "RelativeStable" or not first.endswith("/RelativeModel.lean")
                        or not text.splitlines()[int(line) - 1].startswith("private theorem ")):
                    raise ValueError(f"Repeated projection declaration {item}")
                continue
            targets[item] = file, line
    for line, (kind, name) in index(MODULE, code).items():
        target = READING + "." + rename(name, names, MODULE)
        file, loc = targets.pop((kind, target))
        first, last = PROVIDERS[file.split("/")[-1][:-5]]
        if not first <= int(line) <= last:
            raise ValueError(f"Wrong provider for {MODULE}:{line}")
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=file,
                   reading_line=loc)
    if targets:
        raise ValueError(f"Unmapped grid declarations {targets}")


def comparisons(directory):
    names = grid_names(directory)
    code = original(directory, MODULE)
    rows = list(source_rows(code, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check grid tensor ledger")
    body = rename(stripped(code), names, MODULE)
    shared = READING + ".LinearSystems"
    body = body.replace("SubquotientAction.", shared + ".Coordinates.GaussianGrid.SubquotientAction.")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    # Force private theorem lookup to use the same first provider as the ledger.
    check = TRANSPORT.replace("if let some n' := privateToUserName? n then r.insert n' n else r", """
    if let some n' := privateToUserName? n then
      if (`_private.RationalAbc.LocalEstimate.RelativeStable).isPrefixOf n &&
          ((`_private.RationalAbc.LocalEstimate.RelativeModel).isPrefixOf ((r.find? n').getD .anonymous))
      then r else r.insert n' n
    else r""")
    # This subalgebra depends only on the shared valued space and mapEnd.
    # Compare its two original bodies directly. Renaming every constant
    # here would also redirect Lean's generated proof auxiliaries.
    shared_pair = READING + ".LinearSystems.Coordinates.GaussianGrid.stabilizerPair"
    check = check.replace("let val ← align aVal",
                          f"let val ← if b == `{shared_pair} then pure aVal else align aVal")
    check = check.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    check = check.replace("EXPECTED_VALUES", str(sum(r["kind"] == "def" for r in rows)))
    return (f"noncomputable section\nnamespace {ISOLATED}\nopen {shared}\n{body}\n"
            f"end {ISOLATED}\nend\n{check}")


SUITES = {TABLE: comparisons}
