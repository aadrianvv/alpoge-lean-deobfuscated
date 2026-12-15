#!/usr/bin/env bash
# Native, one-check receipt for the law/collision/threshold companion.
# Run from the clean proof-only checkout, not from a verifier worktree.
set -euo pipefail

readonly TINY_SHA=64a1a2d8529dd40acf082ee55f5091ae7c6ac52b
readonly TINY_RECEIPT=49553969276
readonly TINY_ARTIFACT=16886546258
readonly TINY_ARTIFACT_SHA=42caf435c85d987da349a0b2a6cc5e3b81fcd7117026826aab647426ea4a396c
readonly PRIOR_COUPLING_MERGE=0a289dd5ea739e39c69030b10de0078475703279
: "${SOURCE_SHA:?exact proof-only commit on top of frozen tiny}"
: "${RECEIPT_DIR:?fresh receipt directory outside the proof checkout}"
[[ "$SOURCE_SHA" =~ ^[0-9a-f]{40}$ ]]
root=$(pwd -P)
test "$(git rev-parse --show-toplevel)" = "$root"
test "$(git rev-parse HEAD)" = "$SOURCE_SHA"
git merge-base --is-ancestor "$TINY_SHA" "$SOURCE_SHA"
git merge-base --is-ancestor "$PRIOR_COUPLING_MERGE" "$TINY_SHA"
test -z "$(git status --porcelain=v1 --untracked-files=all)"
RECEIPT_DIR=$(realpath -m "$RECEIPT_DIR")
case "$RECEIPT_DIR/" in "$root/"*) echo "Use a receipt directory outside the proof checkout" >&2; exit 1 ;; esac
mkdir -p "$RECEIPT_DIR"
test -z "$(find "$RECEIPT_DIR" -mindepth 1 -maxdepth 1 -print -quit)"
failure_marker() {
  result=$?
  if [ "$result" -ne 0 ]; then
    rm -f "$RECEIPT_DIR/SUCCESS.txt" "$RECEIPT_DIR/checksums.sha256"
    printf 'Pinned companion replay did not complete (exit %s).\n' "$result" > "$RECEIPT_DIR/FAILURE.txt"
  fi
}
trap failure_marker EXIT

export PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
git diff --check "$TINY_SHA" "$SOURCE_SHA"
cat > "$RECEIPT_DIR/companion-files.sha256" <<'COMPANION'
c4998947f3bc0e417973770599da81efe923a649d9c77f3d27835d7d10daed7f  ErdosSzemeredi/ConditionalEntropyLaws.lean
d3ca03ff5922d252f5387fb4280cb0a5809ea9104fa564cea459b0c2e576eb24  ErdosSzemeredi/ConditionalEntropyLaws.md
5b6d1456d2d770e561678974f464faff31c42c63f0317bb4eba18f5b07755ba2  ErdosSzemeredi/CopyDisagreementEntropy.lean
ed7a8f79924795236828b5906aab531eb04eeae2051411fd3da46aac76081023  ErdosSzemeredi/CopyDisagreementEntropy.md
0b2df908ecf3dc0823de8ffee7e9771936f462c3643fa439f63bf780bfc227db  ErdosSzemeredi/CopyEntropyThreshold.lean
f45f7626e4da35e8e5854b1de917eb8dc0b3d455308d4af2ee30f52aa6a31d12  ErdosSzemeredi/CopyEntropyThreshold.md
fd37209396838e529e03a056a96655e556d5558a0ce2ff6edd018f46975347f4  ErdosSzemeredi/Replay/CheckCopyEntropyThreshold.lean
a75ae1b8557b7374cc592439eec5e9ec916fe7d92edb5984b4d3535f71ed3c91  ErdosSzemeredi/Replay/check_copy_entropy_threshold.py
COMPANION
cat > "$RECEIPT_DIR/frozen-tiny-files.sha256" <<'TINY'
dd2a31a6a96ee48ddb78de6a67d9dff4d487b4e4dd8e674164d13d0e6f291067  ErdosSzemeredi/Replay/CheckTinyEntropyBudget.lean
5ec7baf7769abaaf1637b11f5961d9d84d1336992668e516bc5a93b347649caf  ErdosSzemeredi/Replay/CheckTinyEntropyContraction.lean
31ca8e4c9597c3f4eccb581b09c171a74f5c98e38f314f07b5cd8b0ad4d71199  ErdosSzemeredi/Replay/CheckTinyEntropyPrediction.lean
3edee0848f87b0ef173526f0fb02d5811eafa180be0414eed7c0da8bdc1973ba  ErdosSzemeredi/Replay/CheckTinyEntropyProductAverage.lean
9d213b5eb0ef3805e8d1b21c06330159868d70cda68a522cbab9987a37620b5a  ErdosSzemeredi/Replay/CheckTinyEntropyRefinement.lean
e058d2c766527d599fd09749db49e4d0f4cd32883563314ab7b54d1fe460c8b8  ErdosSzemeredi/Replay/CheckTinyEntropySideCharges.lean
bf71087a62c0d5ac238012082e14fc0a144d0e7f723587e8dc6eccb003824d0b  ErdosSzemeredi/Replay/check_tiny_entropy_budget.py
b182f89ee39d4d422b799f65ae2106e5721a0aaae68354e919eca064e691a6d3  ErdosSzemeredi/Replay/check_tiny_entropy_contraction.py
a78b83860002f738aa1b4616cb92f42f52e66b43110e8a4311ff93de00cf4d92  ErdosSzemeredi/Replay/check_tiny_entropy_prediction.py
a416d5bb27d6c50b412fcb9de7a6b46283b8c440169de86a6ea4edab83a484ac  ErdosSzemeredi/Replay/check_tiny_entropy_product_average.py
f70c58a24596c23cf040ca2b1fdee323c5181c153f525edab131d82ca29ec31c  ErdosSzemeredi/Replay/check_tiny_entropy_refinement.py
bbf5385b828c9178400d1b6fe1d5e22f499813dcdddf2227608927732339f227  ErdosSzemeredi/Replay/check_tiny_entropy_side_charges.py
f25f4673ca5d972859e6925a6ff475eb734e9c3e052ff23717843a04d42d0320  ErdosSzemeredi/TinyEntropy.md
d1ec1219306fddc5f474190938e82d528b99c96b2484e305ce4fff20e9d5559d  ErdosSzemeredi/TinyEntropyBudget.lean
918e43491ecccacae1552d617a14489ae1ab14cca29455b83a93c3de05a222e3  ErdosSzemeredi/TinyEntropyContraction.lean
50bedd6588dcf40539d6d62230ed38d609ba4af1017fa617e7b7674430aed938  ErdosSzemeredi/TinyEntropyContraction.md
d81c4acc459fe53de4634be8c49a3c3ece2e6b858373f30d7bf73c5f120bb628  ErdosSzemeredi/TinyEntropyPrediction.lean
baaa9c75b1d3766681526625ac9b4e8d5cf75e3deaa3ac16db668c2b6eea1524  ErdosSzemeredi/TinyEntropyPrediction.md
f1df8669d0bc92c0b6d1236bb4883b8a5057a5b3c2d64d3593c7c3ec0199e354  ErdosSzemeredi/TinyEntropyProductAverage.lean
5b20eee9a678d5186eff55ed10217585af3e3d384043929cfd951bcbcd745b34  ErdosSzemeredi/TinyEntropyProductAverage.md
47e6be641f1268651219d94e77577c1ccfd877dff11c3fcce350211a608965e4  ErdosSzemeredi/TinyEntropyRefinement.lean
768174384b56ac0f0f498df7b76b9fadf0277e6313c3458f607ebb92be3f54cf  ErdosSzemeredi/TinyEntropyRefinement.md
883af3105b32556d95dc21c628fe790dda83fbac6ceec9bf7726ae63d27aafd7  ErdosSzemeredi/TinyEntropySideCharges.lean
b74810dfa4c041f63327d3dfe69c629723f581f9d9afcb310717d8b2425b6201  ErdosSzemeredi/TinyEntropySideCharges.md
TINY
awk '{printf "A\t%s\n", $2}' "$RECEIPT_DIR/companion-files.sha256" | LC_ALL=C sort > "$RECEIPT_DIR/required-changes.txt"
git diff --name-status --no-renames "$TINY_SHA" "$SOURCE_SHA" | LC_ALL=C sort | tee "$RECEIPT_DIR/changed-paths.txt"
diff -u "$RECEIPT_DIR/required-changes.txt" "$RECEIPT_DIR/changed-paths.txt"
test "$(wc -l < "$RECEIPT_DIR/changed-paths.txt")" -eq 8
protect=(Edition data/example-checks.tsv data/checked.tsv lakefile.toml lean-toolchain lake-manifest.json
  ErdosSzemeredi/ConditionalCrossEntropy.lean
  ErdosSzemeredi/CheckConditionalCopyHalfDensity.lean ErdosSzemeredi/ConditionalCopyHalfDensity.lean
  ErdosSzemeredi/ConditionalCopyHalfDensity.md ErdosSzemeredi/CoupledSeparation.lean
  ErdosSzemeredi/CoupledSeparation.md ErdosSzemeredi/Replay/CheckCoupledSeparation.lean
  ErdosSzemeredi/Replay/check_coupled_separation.py)
git diff --exit-code "$TINY_SHA" "$SOURCE_SHA" -- "${protect[@]}"
check_inputs() {
  sha256sum -c "$RECEIPT_DIR/companion-files.sha256"
  sha256sum -c "$RECEIPT_DIR/frozen-tiny-files.sha256"
}
check_inputs | tee "$RECEIPT_DIR/source.before.log"

{
  printf 'frozen_tiny=%s\nfrozen_tiny_run=%s\nfrozen_tiny_artifact=%s\nfrozen_tiny_artifact_sha256=%s\ncompanion_source=%s\n' \
    "$TINY_SHA" "$TINY_RECEIPT" "$TINY_ARTIFACT" "$TINY_ARTIFACT_SHA" "$SOURCE_SHA"
  test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.1"
  version=$(lake env lean --version); printf '%s\n' "$version"
  grep -Fq "version 4.34.1" <<<"$version"
  grep -Fq "5045d0056413266e57c625dcd7c365b10e377c52" <<<"$version"
  lake env lean --print-prefix
  rev=$(git -C .lake/packages/mathlib rev-parse HEAD); printf 'mathlib=%s\n' "$rev"
  test "$rev" = d13f23b723b8a846827a245b89c10fc7d3f11612
  test -z "$(git -C .lake/packages/mathlib status --porcelain=v1 --untracked-files=no)"
  python3 --version
  sha256sum lean-toolchain lake-manifest.json lakefile.toml scripts/check.py scripts/check_examples.py
} | tee "$RECEIPT_DIR/environment.txt"

python3 scripts/check_examples.py ErdosSzemeredi --plan | tee "$RECEIPT_DIR/stock-plan.txt"
if grep -Eq 'TinyEntropy|CopyEntropyThreshold|ConditionalEntropyLaws|CopyDisagreementEntropy|/Replay/' "$RECEIPT_DIR/stock-plan.txt"; then
  echo "Focused comparisons unexpectedly entered the stock check" >&2; exit 1
fi
python3 - <<'PY' | tee "$RECEIPT_DIR/stock-fingerprint.log"
import sys
sys.path.insert(0, "scripts")
import check_examples as examples
expected = "511ba06f04857e6dbfc1d7579e4681ab8b78f86bd69eb31b6cba129b41b847a3"
recorded = examples.read_records()["ErdosSzemeredi"]
actual = examples.fingerprint(examples.ROOT / "ErdosSzemeredi")
if recorded != expected or actual != expected:
    raise SystemExit(f"Unexpected stock fingerprint: recorded={recorded}, computed={actual}")
print(f"ErdosSzemeredi stock record and fresh fingerprint unchanged: {actual}")
PY

if [[ -n "${ARCHIVE_DIR:-}" && -n "${MEMBER_DIR:-}" ]]; then
  echo "Set exactly one of ARCHIVE_DIR or MEMBER_DIR" >&2; exit 1
fi
cat > "$RECEIPT_DIR/archive-members.sha256" <<'MEMBERS'
0825b58945cb4d8fbe2797f03f4ff7c6d8cfefe96bd5764e53018594b45d33ea  M07443.lean
2c7c7422547a991d0aa54b31dedb5246dbeee435f62273c98c0c77f0f3ede7a0  M10633.lean
6ecd46a6861edb5948ef4b5fa6cbc23558fad087e9406fb000d7cbbdf055d576  M16015.lean
351362b3bfc473eaf3cc5aa9d87f46414940fb8b59506db0cd0ab179b2042f93  M46938.lean
268e0c07d211e5aa6b1c61229592b5b50b908d73ed983ec5e710faf0c781e3c6  M58859.lean
ce792d3140973cac7c3d2fb4272a1f83c533e86da64f85f9f8e7f6a095586e71  M63642.lean
335eebb5eff4b57d4763d36ae6a2bd7bb720368451b1c0bf9024e16635ba188e  M64160.lean
4655ee3a895a70274976fc3a9da4575315f8fea467c67a23d3d2f2163f33f062  M77800.lean
56d46ea9e3b47454c74a716f5509f956c94ab2998aeba5fd0379809567b62d02  M79585.lean
784c09bcefee729069030b5f4a528bb41e618ae10cc4b5163f3a551f837640ec  M81364.lean
5e01c577a486f6bf146c5e457ced82d41305a285c8d69d6b183ac815ef4d3b86  M90936.lean
fd8a904c3472d9791dd3a091aa198838a349222dab8311e3c6c633a9497eafc7  M96991.lean
MEMBERS
if [ -n "${ARCHIVE_DIR:-}" ]; then
  ARCHIVE_DIR=$(realpath "$ARCHIVE_DIR")
  cat > "$RECEIPT_DIR/official-tarballs.sha256" <<'ARCHIVES'
2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef  Arithmetic_part4of14.tar.gz
4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a  Arithmetic_part5of14.tar.gz
ARCHIVES
  archive_root=$ARCHIVE_DIR
  archive_manifest=official-tarballs.sha256
  input=(--archive-dir "$ARCHIVE_DIR")
  printf '%s\n' "Full official tarballs and extracted members checked" | tee "$RECEIPT_DIR/archive-mode.txt"
else
  : "${MEMBER_DIR:?directory of all twelve exact original members}"
  MEMBER_DIR=$(realpath "$MEMBER_DIR")
  archive_root=$MEMBER_DIR
  archive_manifest=archive-members.sha256
  input=(--archive-members-dir "$MEMBER_DIR")
  printf '%s\n' "Individual original member verification; no complete tarball checked" | tee "$RECEIPT_DIR/archive-mode.txt"
fi
check_archives() (
  cd "$archive_root"
  sha256sum -c "$RECEIPT_DIR/$archive_manifest"
)
check_archives | tee "$RECEIPT_DIR/archive.before.log"

driver=ErdosSzemeredi/Replay/check_copy_entropy_threshold.py
python3 "$driver" --plan | tee "$RECEIPT_DIR/native-plan.txt"
# One actual native run. None of the tiny, law, or collision drivers' main()
# are invoked; the new checker compares the three companion stages together.
lake env python3 "$driver" "${input[@]}" 2>&1 | tee "$RECEIPT_DIR/native-comparison.log"
grep -Fq 'Generated archive comparison SHA-256: 3bdc5bdebb37f1bb68d2b78726f051d90afce876f29015886c13ca04ead82a2c' "$RECEIPT_DIR/native-comparison.log"
test "$(grep -Ec 'Checked [^ ]+: axioms' "$RECEIPT_DIR/native-comparison.log")" -eq 26
for declaration in \
  ErdosSzemerediTeaching.conditionalEntropyLeOfRefinement \
  w387988.w898504.w403676.archivedThresholdRefinementLaw \
  ErdosSzemerediTeaching.finiteEntropyLaws w387988.w898504.w112242 \
  ErdosSzemerediTeaching.entropyBoundFromRareCopyDisagreement w387988.w898504.w907906 \
  ErdosSzemerediTeaching.copyEntropyContractsAtExponentialThreshold w387988.w898504.w363232.w862531 \
  ErdosSzemerediTeaching.copyEntropyContractsAtDyadicThreshold w387988.w898504.w363232.w388857; do
  grep -Fq "Checked $declaration: axioms" "$RECEIPT_DIR/native-comparison.log"
done

# Source-only check last, never --record. Keep the prior pinned receipt distinct.
python3 scripts/check.py 2>&1 | tee "$RECEIPT_DIR/source-check.log"
test -s "$RECEIPT_DIR/source-check.log"
check_archives | tee "$RECEIPT_DIR/archive.after.log"
cmp "$RECEIPT_DIR/archive.before.log" "$RECEIPT_DIR/archive.after.log"
check_inputs | tee "$RECEIPT_DIR/source.after.log"
cmp "$RECEIPT_DIR/source.before.log" "$RECEIPT_DIR/source.after.log"
git diff --exit-code "$TINY_SHA" HEAD -- "${protect[@]}"
test "$(git rev-parse HEAD)" = "$SOURCE_SHA"
test -z "$(git status --porcelain=v1 --untracked-files=all)"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
test -z "$(git -C .lake/packages/mathlib status --porcelain=v1 --untracked-files=no)"

printf 'Pinned companion and source checks passed for %s on frozen tiny parent %s.\n' \
  "$SOURCE_SHA" "$TINY_SHA" > "$RECEIPT_DIR/SUCCESS.txt"
(
  cd "$RECEIPT_DIR"
  sha256sum -- *.log *.txt *.sha256 > checksums.tmp
  mv checksums.tmp checksums.sha256
  sha256sum -c checksums.sha256
)
