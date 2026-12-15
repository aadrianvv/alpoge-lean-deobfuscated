"""Replay the literal P.M92478 tail only in a temporary directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOPIC = HERE.parent
MEMBER = "Arithmetic/project-05/src/P/M92478.lean"
MIRROR = ("https://raw.githubusercontent.com/Deicyde/alpoge-dec14/"
          "e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/" + MEMBER)
SIZE = 11273
LINES = 204
MEMBER_SHA = "45aad167b84cdf96deeec4cba16cb6eb1a95d1cb280144c65b117c6fc51f92e6"
PART7_SHA = "cc06dc1c962f630d2ba1e245543e52f4e15fc0015298c1797317c3977b692ea5"
SLICES = {
    (33, 49): "e34c2e4b881f10507a140ef48c9ec6e1d36f0088e71c37400f6ea378be2790ae",
    (165, 202): "8c4c62905e6cc564bde2ec7243c980ea153d30c632fa245e3e9dcba693a4c518",
}
MARKER = re.compile(rb"(?m)^-- INSERT P\.M92478:([0-9]+)-([0-9]+)\n")
GENERATED = Path("Notes/MahlerHeightBalance/Replay/LocalTail.lean")


def whole_file_hash(path):
    digest = sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
    return digest.hexdigest()


def read_member(args):
    if args.archive is not None:
        if whole_file_hash(args.archive) != PART7_SHA:
            raise ValueError("The complete archive does not match the official part-7 checksum")
        with tarfile.open(args.archive, "r:gz") as archive:
            member = archive.getmember(MEMBER)
            if not member.isfile() or member.size != SIZE:
                raise ValueError("Unexpected archive member type or size")
            with archive.extractfile(member) as stream:
                return stream.read(SIZE + 1)
    if args.source is not None:
        with args.source.open("rb") as stream:
            return stream.read(SIZE + 1)
    with urlopen(MIRROR, timeout=30) as stream:
        return stream.read(SIZE + 1)


def render(template, member):
    if len(member) != SIZE or sha256(member).hexdigest() != MEMBER_SHA:
        raise ValueError("P.M92478 failed authenticated member-byte verification")
    lines = member.splitlines(keepends=True)
    if len(lines) != LINES or not all(line.endswith(b"\n") for line in lines):
        raise ValueError("Unexpected P.M92478 physical lines")
    found = [tuple(map(int, match.groups())) for match in MARKER.finditer(template)]
    if found != list(SLICES):
        raise ValueError("Unexpected or duplicate archive slice markers")
    if template.count(b"-- INSERT P.M92478:") != len(SLICES):
        raise ValueError("Malformed archive slice marker")
    if re.search(rb"(?m)^-- ARCHIVE (?:BEGIN|END)", template):
        raise ValueError("The authored template already contains a materialized archive block")

    def insert(match):
        first, last = map(int, match.groups())
        body = b"".join(lines[first - 1:last])
        if sha256(body).hexdigest() != SLICES[first, last]:
            raise ValueError(f"Unexpected bytes in authenticated block {first}–{last}")
        return (
            f"-- ARCHIVE BEGIN P.M92478:{first}-{last}\n".encode()
            + body
            + b"-- ARCHIVE END\n"
        )

    return MARKER.sub(insert, template)


def compile_file(source, source_root, objects, env, cwd):
    object_file = (objects / source.relative_to(source_root)).with_suffix(".olean")
    object_file.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [
            "lean", "-R", str(source_root), "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
            "-o", str(object_file), str(source),
        ],
        env=env, cwd=cwd, check=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive", type=Path, help="official Arithmetic_part7of14.tar.gz")
    source.add_argument("--source", type=Path, help="a raw local M92478.lean archive member")
    source.add_argument("--fetch", action="store_true", help="read the pinned mirror member")
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    choice = args.archive is not None or args.source is not None or args.fetch
    if args.plan and (choice or args.verify_only):
        parser.error("--plan is separate from authentication and replay")
    if not args.plan and not choice:
        parser.error("Choose --archive, --source, or --fetch")

    if args.plan or not args.verify_only:
        sys.path.insert(0, str(ROOT / "scripts"))
        from check_examples import plan
        targets, files = plan(TOPIC)
        # The optional replay needs the authored modules but never the stock check.
        files = [(file, root) for file, root in files if file != TOPIC / "Check.lean"]
    if args.plan:
        print("Use existing pinned Mathlib/Edition objects; this script does not invoke lake build.")
        print(*targets, *(str(file.relative_to(ROOT)) for file, _ in files),
              f"{GENERATED} (generated outside checkout)", sep="\n")
        return

    content = render((HERE / "LocalTail.recipe").read_bytes(), read_member(args))
    digest = sha256(content).hexdigest()
    print(f"Authenticated P.M92478 member and two archive slices: {digest}", flush=True)
    if args.verify_only:
        return

    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        parser.error("Run through lake env after building the stock checker inputs")
    with TemporaryDirectory(prefix="mahler-height-balance-") as directory:
        work = Path(directory)
        objects, sources = work / "objects", work / "sources"
        generated = sources / GENERATED
        generated.parent.mkdir(parents=True)
        generated.write_bytes(content)
        env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]
        for file, root in files:
            compile_file(file, root, objects, env, ROOT)
        compile_file(generated, sources, objects, env, ROOT)
    print(f"Exact ephemeral P.M92478 tail replay passed: {digest}")


if __name__ == "__main__":
    main()
