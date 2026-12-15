#!/usr/bin/env bash
set -euo pipefail

cd "$GITHUB_WORKSPACE"
bundle=.github/dot-replay-entropy-coupled
out="$RUNNER_TEMP/entropy-coupled-receipt"
archive="$RUNNER_TEMP/entropy-coupled-archive"
ledger=data/example-checks.tsv
driver=ErdosSzemeredi/Replay/check_coupled_separation.py
mkdir -p "$out" "$archive"

# One verification commit on the reviewed fresh upstream base.
test "$(git rev-parse HEAD^)" = "$UPSTREAM_BASE"
test -z "$(git status --porcelain=v1 --untracked-files=all)"
git diff --name-only "$UPSTREAM_BASE" HEAD | tee "$out/source-paths.txt"
python3 - "$out/source-paths.txt" <<'PY'
from pathlib import Path
import sys

required = {
    '.github/workflows/dot-replay-entropy-coupled.yml',
    '.github/dot-replay-entropy-coupled/replay.sh',
    '.github/dot-replay-entropy-coupled/guard_entropy_inputs.py',
    '.github/dot-replay-entropy-coupled/entropy_inputs.json',
    'ErdosSzemeredi/CheckConditionalCopyHalfDensity.lean',
    'ErdosSzemeredi/ConditionalCopyHalfDensity.lean',
    'ErdosSzemeredi/ConditionalCopyHalfDensity.md',
    'ErdosSzemeredi/CoupledSeparation.lean',
    'ErdosSzemeredi/CoupledSeparation.md',
    'ErdosSzemeredi/Replay/CheckCoupledSeparation.lean',
    'ErdosSzemeredi/Replay/check_coupled_separation.py',
}
optional = {'ErdosSzemeredi/README.md'}
actual = set(Path(sys.argv[1]).read_text().splitlines())
if not required <= actual or not actual <= required | optional:
    raise SystemExit(f'Unexpected staging scope: missing {required - actual}, extra {actual - required - optional}')
PY
git diff --check "$UPSTREAM_BASE" HEAD
git show "$UPSTREAM_BASE:$ledger" > "$out/upstream-example-checks.tsv"
cmp "$ledger" "$out/upstream-example-checks.tsv"

{
  printf 'base=%s\nhead=%s\n' "$UPSTREAM_BASE" "$(git rev-parse HEAD)"
  printf 'workflow=%s\n' "$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID"
  test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
  test "$(command -v lean)" = "$RUNNER_TEMP/lean-4.34.1-linux/bin/lean"
  lean_version=$(lake env lean --version)
  printf '%s\n' "$lean_version"
  grep -Fq 'version 4.34.1' <<<"$lean_version"
  grep -Fq '5045d0056413266e57c625dcd7c365b10e377c52' <<<"$lean_version"
  mathlib=$(git -C .lake/packages/mathlib rev-parse HEAD)
  printf 'mathlib=%s\n' "$mathlib"
  test "$mathlib" = d13f23b723b8a846827a245b89c10fc7d3f11612
  test -z "$(git -C .lake/packages/mathlib status --porcelain=v1 --untracked-files=no)"
  python3 --version
  python3 -c 'import sys; assert sys.version_info >= (3, 11)'
  sha256sum scripts/check_examples.py scripts/check.py "$bundle"/*.py "$bundle"/*.json "$bundle"/replay.sh
} | tee "$out/environment.txt"

# Stock scope: this is the official receipt for A and the previous examples only.
python3 scripts/check_examples.py ErdosSzemeredi --plan | tee "$out/stock-plan.txt"
grep -Fxq 'ErdosSzemeredi/CheckConditionalCopyHalfDensity.lean' "$out/stock-plan.txt"
if grep -Eq 'CoupledSeparation|/Replay/' "$out/stock-plan.txt"; then
  echo 'The stock planner unexpectedly includes a focused B input' >&2
  exit 1
fi
lake env python3 scripts/check_examples.py ErdosSzemeredi --record 2>&1 | tee "$out/stock.log"
cp "$ledger" "$out/example-checks.tsv"
python3 - "$out/upstream-example-checks.tsv" "$out/example-checks.tsv" "$EXPECTED_ERDOS_INPUTS" <<'PY' | tee "$out/stock-row.tsv"
from pathlib import Path
import csv
import sys

def read(path):
    with Path(path).open(newline='', encoding='utf-8') as stream:
        rows = list(csv.reader(stream, delimiter='\t'))
    if rows[0] != ['example', 'inputs_sha256']:
        raise SystemExit(f'Bad receipt table header: {path}')
    entries = dict(rows[1:])
    if len(entries) != len(rows) - 1:
        raise SystemExit(f'Duplicate receipt keys: {path}')
    return entries

old, new = map(read, sys.argv[1:3])
key, expected = 'ErdosSzemeredi', sys.argv[3]
if key not in old or old[key] == expected or new != (old | {key: expected}):
    raise SystemExit('Stock record did not change exactly the expected ErdosSzemeredi row')
print(key, expected, sep='\t')
PY
git diff -- "$ledger" > "$out/ledger.diff"
git diff --check
test "$(git status --porcelain=v1 --untracked-files=all)" = " M $ledger"

# Focused B: authenticate both official archive members and the generated comparison.
archive_name=Arithmetic_part4of14.tar.gz
curl -fsSL --retry 3 --max-time 180 \
  "https://math.mit.edu/~drew/alpoge-anon-claude/source/$archive_name" \
  -o "$archive/$archive_name"
printf '%s  %s\n' 2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef "$archive_name" > "$out/archive.sha256"
(cd "$archive" && sha256sum -c "$out/archive.sha256") | tee "$out/archive-check.log"
cp "$bundle/entropy_inputs.json" "$out/entropy_inputs.json"
python3 "$driver" --plan | tee "$out/focused-plan.txt"
guard=(python3 "$bundle/guard_entropy_inputs.py" "$bundle/entropy_inputs.json" coupled --repo "$PWD")
"${guard[@]}" | tee "$out/inputs.before.json"
python3 -c 'import json,sys; assert json.load(open(sys.argv[1]))["input_sha256"] == sys.argv[2]' \
  "$out/inputs.before.json" "$EXPECTED_FOCUSED_INPUTS"
lake env python3 "$driver" --archive-dir "$archive" 2>&1 | tee "$out/focused.log"
grep -Fq 'Checked ErdosSzemerediTeaching.coupledSeparationWithLargeFibre: axioms' "$out/focused.log"
grep -Fq 'Checked ArithmeticResults.SumProduct2.LargeFibreSeparation.coupled_separation_large_fibre_bound: axioms' "$out/focused.log"
"${guard[@]}" | tee "$out/inputs.after.json"
cmp "$out/inputs.before.json" "$out/inputs.after.json"
cmp "$ledger" "$out/example-checks.tsv"

# Whole-tree source checks after both Lean checks, with only the recorded row dirty.
python3 scripts/check.py 2>&1 | tee "$out/source-check.log"
cmp "$ledger" "$out/example-checks.tsv"
test "$(git status --porcelain=v1 --untracked-files=all)" = " M $ledger"
printf '%s\n' 'Both pinned scopes and the source check passed.' | tee "$out/SUCCESS.txt"
(
  cd "$out"
  sha256sum -- archive-check.log archive.sha256 entropy_inputs.json environment.txt example-checks.tsv \
    focused-plan.txt focused.log inputs.after.json inputs.before.json ledger.diff source-check.log \
    source-paths.txt stock-plan.txt stock-row.tsv stock.log SUCCESS.txt upstream-example-checks.tsv > checksums.sha256
)
