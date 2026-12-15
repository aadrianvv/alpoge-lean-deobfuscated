"""Verify the filtration cone over the checked Hadamard and metric cone interfaces."""

import csv

from check_abc import ROOT, original
from check_filtrations import LATTICE, TABLES, bodies, render
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, slice_body, stripped, validate_model

TABLE = "abc-filtration-cone"
FILE = "RationalAbc/LocalEstimate/FiltrationCone.lean"
MODULES = ("P.M68411", "P.M44585")
NAMES = {
    "w927665": "ConeConstruction", "w933449": "mixedMoment_self",
    "w041703": "mixedMoment_self_eq_integral_fst_sq",
    "w097041": "mixedMoment_self_eq_integral_snd_sq",
    "w509776": "integral_quadratic", "w561736": "dist_sq_eq_mixedMoments",
    "w486635": "mixedMoment_scale", "w955736": "scale_one", "w276333": "scale_zero",
    "w050970": "mixedMoment_scale_right", "w938320": "mixedMoment_const_zero",
    "w656578": "dist_const_zero_sq", "w830909": "mixedMoment_sum_self",
    "w504928": "mixedMoment_sum_right", "v257266": "hadamardSpace",
    "v452909": "filtrationMetric_complete", "v767560": "HadamardSpace",
    "w878157": "of_dense_midpoints", "w814898": "hMoment",
    "w374550": "scale_mul", "w352072": "dist_scale", "w731190": "dist_scale_ray",
    "w163662": "dist_half_sum", "w903466": "MetricCone",
    "w889043": "dist_smul", "w373261": "dist_smul_ray", "w530770": "coneInner",
    "v974325": "zero_eq_const", "v050755": "smul_eq_scale",
    "w767154": "step_zero", "w927538": "step_smul_of_ne_zero",
    "w880964": "IsOpposite", "w911999": "CancelsOnIndicator",
    "w746031": "CancelsOnSteps", "w469112": "OrthogonalPairs",
    "w224517": "opposite", "w990904": "cancels_on_steps",
}
ANONYMOUS = {18: "instHadamardSpace", 25: "instMetricCone"}


def names_and_inputs(directory):
    lattice = validate_model(directory)
    names = lattice.copy()
    with (ROOT / "data/filtration-names.tsv").open(encoding="utf-8") as stream:
        names.update((r["original"], r["reading"]) for r in csv.DictReader(stream, delimiter="\t"))
    # Re-elaborate the lattice and filtration inputs under the isolated prefix.
    # Reuse the same HadamardSpace and MetricCone as the already checked cone library.
    initial = {m: slice_body(directory, m, (), "") for m in LATTICE}
    blocks = [render(initial, lattice, ISOLATED), "end"]
    for _, modules in TABLES.values():
        source = bodies({m: original(directory, m) for m in modules})
        blocks.extend([render(source, names, ISOLATED), "end"])
    return names | NAMES, blocks


def named(module, text):
    if module == "P.M44585":
        lines = text.splitlines()
        for i, name in ANONYMOUS.items():
            if not lines[i - 1].startswith("instance : "):
                raise ValueError(f"Expected an anonymous instance at {module}:{i}")
            lines[i - 1] = lines[i - 1].replace("instance :", f"instance {name} :", 1)
        text = "\n".join(lines)
    return text


def source_rows(archive, names):
    text = (ROOT / FILE).read_text(encoding="utf-8")
    targets = {item: line for line, item in index(FILE, text).items()}
    for module, code in archive.items():
        for line, (kind, name) in index(module, named(module, code)).items():
            target = READING + "." + rename(name, names, module)
            loc = targets.pop((kind, target))
            if module == "P.M44585" and int(line) in ANONYMOUS:
                name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
                if int(line) == 18:
                    kind = "theorem instance"
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped filtration cone declarations")


def cone_source(archive, names, prefix):
    blocks = [f"noncomputable section\nnamespace {prefix}\nopen RationalAbcReading.Lifts"]
    for m, code in archive.items():
        body = rename(stripped(named(m, code)), names, m)
        blocks.append(f"-- Project 11 · {m}\nsection\n{body}\nend")
    blocks.append(f"end {prefix}")
    return "\n\n".join(blocks) + "\nend\n"


def comparisons(directory):
    archive = {m: original(directory, m) for m in MODULES}
    names, blocks = names_and_inputs(directory)
    rows = list(source_rows(archive, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the filtration cone ledger")
    blocks.append(cone_source(archive, names, ISOLATED))
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    values = sum(r["kind"] in {"def", "abbrev", "instance"} for r in rows)
    proved = ", ".join("`" + r["reading_name"] for r in rows if r["kind"] == "theorem instance")
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proved)
    blocks.append(check.replace("EXPECTED_VALUES", str(values)))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
