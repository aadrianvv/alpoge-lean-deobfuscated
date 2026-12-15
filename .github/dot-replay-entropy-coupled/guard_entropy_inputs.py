"""Verify the focused entropy replay inputs and expected generated Lean sources.

This is a preflight guard only. It never invokes Lean or modifies a checkout.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory


def file_in(root, relative):
    file = (root / relative).resolve(strict=True)
    if not file.is_relative_to(root) or not file.is_file():
        raise ValueError(f"Not a file inside the checkout: {relative}")
    return file


def verify(root, stage):
    for relative, expected in sorted(stage["repo_sha256"].items()):
        actual = sha256(file_in(root, relative).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"{relative}: expected {expected}, got {actual}")
    with TemporaryDirectory() as work:
        directory = Path(work)
        for driver, function in stage["project"]:
            # Evaluate only the exact, pre-verified focused replay scripts.
            if driver not in stage["repo_sha256"]:
                raise ValueError(f"Unverified projection driver: {driver}")
            exports = runpy.run_path(str(file_in(root, driver)))
            exports[function](directory)
        generated = {
            file.relative_to(directory).as_posix(): sha256(file.read_bytes()).hexdigest()
            for file in sorted(directory.rglob("*")) if file.is_file()
        }
        if generated != stage["projected_sha256"]:
            raise ValueError(f"Generated source mismatch: {generated}")
    digest = sha256()
    for prefix, rows in (("repo/", stage["repo_sha256"]), ("projected/", generated)):
        for path, key in sorted(rows.items()):
            digest.update((prefix + path).encode("utf-8") + b"\0" + bytes.fromhex(key))
    return {"input_sha256": digest.hexdigest(), "projected_sha256": generated}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("stage", choices=("coupled",))
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    args = parser.parse_args()
    data = args.manifest.read_bytes()
    spec = json.loads(data)
    outcome = verify(args.repo.resolve(strict=True), spec["focused"][args.stage])
    print(json.dumps({"status": "inputs-only; no Lean invoked",
                      "stage": args.stage, "manifest_sha256": sha256(data).hexdigest(),
                      **outcome}, sort_keys=True))


if __name__ == "__main__":
    main()
