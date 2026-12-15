"""Compare the matrix presentation of the pure tensor span on the isolated valued space."""

import csv

import check_valued_subspaces as valued
from check_abc import ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import ISOLATED, READING, TRANSPORT
from check_local_geometry import rename, stripped

TABLE = "abc-tensor-span"
FILE = "RationalAbc/LocalEstimate/TensorSpan.lean"
MODULE = "P.M87291"
NAMES = {
    "w935690": "SubquotientAction", "w012146": "SplitPresentation",
    "w534255": "column_mem", "w631965": "exists_splitPresentation",
    "w696799": "TensorCoordinates", "w554058": "matrixAction_smul_vector",
    "w547207": "matrixAction_eq_sum_columns", "w062944": "dual_matrixAction",
    "w081771": "tensorSpan", "w910535": "smul_vector_mem_pow",
    "w284250": "image_eq_tensorSpan", "w417945": "length_image",
    "w835585": "mem_tensorSpan_iff", "w573381": "hv",
}


def tensor_source(code, names, prefix):
    return (f"noncomputable section\nnamespace {prefix}\n\n-- Project 11 · {MODULE}\n"
            f"{rename(stripped(code), names, MODULE)}\n\nend {prefix}\nend\n")


def comparisons(directory):
    names, blocks = valued.inputs(directory)
    subspaces = valued.translate(stripped(original(directory, valued.MODULE)), names)
    blocks.append(f"noncomputable section\nnamespace {ISOLATED}\n{subspaces}\nend {ISOLATED}\nend")
    names.update(NAMES)
    code = original(directory, MODULE)
    rows = list(source_rows(FILE, {MODULE: code}, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check tensor span ledger")
    blocks.append(tensor_source(code, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "1"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
