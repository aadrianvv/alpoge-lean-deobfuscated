"""Compare the filtration proofs after rebuilding the same archived objects in isolation."""

import csv
from functools import partial

import check_filtration_indicators as ind
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename

TABLES = {
    "abc-filtration-opposition": ("FiltrationOpposition", ("P.M83562", "P.M20991", "P.M66584", "P.M39259")),
}
NAMES = {
    "w790498": "opposite_iff_ae_sum_zero", "w961098": "jointMeasure_of_opposite",
    "w993587": "distribution_of_opposite", "w182818": "firstMoment_of_opposite",
    "w505832": "val_inf_opposite_steps", "w982324": "totalValue_le_opposite_steps",
    "w657772": "inf_opposite_steps_eq_bot_of_null", "w911969": "val_sup_of_inf_eq_bot",
    "w297291": "isCompl_of_opposite_of_no_atom", "w152341": "isCompl_iSup_of_opposite",
    "w648895": "ae_partition_of_isCompl", "w750518": "opposite_of_dense_isCompl",
    "w438148": "opposite_comp", "w419733": "ae_no_atom",
    "w196176": "coneNorm_eq_zero", "w231040": "hInfBot",
    "w103737": "val_inf_le_map", "w336322": "centered_inf_step_le_map",
    "w466033": "coneInner_indicator_le_map", "w798419": "centered_inner_step_le_map",
    "w023146": "coneInner_le_and_coneNorm_eq_map", "w303282": "val_inf_step_eq_of_reverse",
    "w202104": "jointMeasure_map_of_coneInner_le", "w425940": "reflects_order",
    "w652631": "range_mapPreserving", "w697321": "shiftedRelativeIntegral_mapBounded_le",
    "w219764": "dist_mapBounded_le", "w094486": "ValueBounded",
    "w603083": "coneNorm_nonneg", "w883994": "hStepValue", "w948958": "hTotalValue",
    "w994276": "hValueDifference",
    "w584887": "cancelsOnSteps_iff", "w090872": "coneInner_sum_eq_integral_defect",
    "w946192": "val_sup_of_opposite_of_no_atom",
    "w032580": "cancelsOnIndicator_iff_val_le", "w023243": "cancelsOnIndicator_iff_split",
    "w953082": "cancelsOnIndicator_sup_inf", "w426676": "cancelsOnIndicator_closed",
    "w655070": "val_le_of_cancellation_and_step_bounds",
    "w718488": "cancelsOnIndicator_comp", "w776518": "hIntegral",
    "w064423": "isClosed_orthogonal", "w661912": "box_comm", "w677269": "opposite_sum_le",
    "w318804": "hReflectedIntegrable", "w406785": "val_inf_intervalProjection",
    "w519634": "coneInner_indicator_restrictInterval",
    "w382896": "firstMoment_restrictInterval",
}


def inputs(directory):
    names, blocks = ind.inputs(directory)
    for _, modules in ind.TABLES.values():
        blocks.append(cone_source({m: original(directory, m) for m in modules}, names, ISOLATED))
    return names | NAMES, blocks


def comparisons(table, directory):
    names, blocks = inputs(directory)
    for key, (title, modules) in TABLES.items():
        archive = {m: original(directory, m) for m in modules}
        blocks.append(cone_source(archive, names, ISOLATED))
        if key == table:
            break
    else:
        raise ValueError(f"Unknown suite {table}")
    rows = list(ind.source_rows(f"RationalAbc/LocalEstimate/{title}.lean", archive, names))
    with (ROOT / f"data/{table}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError(f"Check ledger {table}")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", str(values)))
    return "\n".join(blocks)


SUITES = {table: partial(comparisons, table) for table in TABLES}
