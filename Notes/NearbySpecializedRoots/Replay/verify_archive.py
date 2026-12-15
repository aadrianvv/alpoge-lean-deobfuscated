"""Authenticate and replay P.M21594's early selection in a temporary directory."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOPIC = Path("Notes/NearbySpecializedRoots")
MEMBER = "Arithmetic/project-04/src/P/M21594.lean"
MIRROR = ("https://raw.githubusercontent.com/Deicyde/alpoge-dec14/"
          "e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/" + MEMBER)
SIZE = 9458
MEMBER_SHA = "ffdb7a632c592b00dce625cf22eac8324a08dedbc42c52483b6af0208590d0f6"
PART5_SHA = "4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a"
SLICES = {
    (18, 36): "ae60e87c3e1c21fcf1d04b18c07693f1630d104df9b2a73993fd19e69244c564",
    (47, 76): "f4bc509699ab2faf82d6a4a3bc02ed63fc591fdc54b5882f4b07700ffe259807",
}
TEMPLATE_SHA = "4ac5b08a19cdcb0518f82586fdb65aaa7089a374407740bb81bf1086c6d4db4c"
GENERATED_SHA = "ce488184ef4644c18957965bfbc01194070d80140befdbe265d39f558a6c5e0b"
MARKER = re.compile(rb"(?m)^-- INSERT P\.M21594:([0-9]+)-([0-9]+)\n")


def read_member(args):
    if args.archive is not None:
        digest = sha256()
        with args.archive.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                digest.update(chunk)
        if digest.hexdigest() != PART5_SHA:
            raise ValueError("The complete archive does not match the official part-5 checksum")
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
    if sha256(template).hexdigest() != TEMPLATE_SHA:
        raise ValueError("The authored template has changed")
    if len(member) != SIZE or sha256(member).hexdigest() != MEMBER_SHA:
        raise ValueError("P.M21594 failed authenticated member-byte verification")
    lines = member.splitlines(keepends=True)
    if len(lines) != 171 or not all(line.endswith(b"\n") for line in lines):
        raise ValueError("Unexpected P.M21594 physical lines")
    found = [tuple(map(int, match.groups())) for match in MARKER.finditer(template)]
    if found != list(SLICES):
        raise ValueError("Unexpected archive slice markers")

    def insert(match):
        first, last = map(int, match.groups())
        body = b"".join(lines[first - 1:last])
        if sha256(body).hexdigest() != SLICES[first, last]:
            raise ValueError(f"Unexpected bytes in authenticated block {first}–{last}")
        return body

    content = MARKER.sub(insert, template)
    if sha256(content).hexdigest() != GENERATED_SHA:
        raise ValueError("The generated ephemeral comparator has changed")
    return content


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--archive", type=Path, help="official Arithmetic_part5of14.tar.gz")
    source.add_argument("--source", type=Path, help="unmodified local P.M21594 archive member")
    source.add_argument("--fetch", action="store_true", help="read a checksum-checked mirror member")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    content = render((HERE / "EarlySelection.recipe").read_bytes(), read_member(args))
    print(f"Authenticated P.M21594 member and two archive slices: {GENERATED_SHA}", flush=True)
    if args.verify_only:
        return
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        parser.error("Use lake env after building the stock checker inputs")
    with TemporaryDirectory(prefix="nearby-specialized-roots-") as directory:
        work = Path(directory)
        obj = work / TOPIC / "Proof.olean"
        obj.parent.mkdir(parents=True)
        generated = work / "EarlySelection.lean"
        generated.write_bytes(content)
        env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
        lean = ["lean", "--error=hasSorry", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-DmaxSynthPendingDepth=3"]
        subprocess.run(lean + ["-R", str(ROOT), "-o", str(obj), str(ROOT / TOPIC / "Proof.lean")],
                       env=env, cwd=ROOT, check=True)
        subprocess.run(lean + ["-R", str(work), str(generated)], env=env, cwd=ROOT, check=True)
    print(f"Exact ephemeral P.M21594 early replay passed: {GENERATED_SHA}")


if __name__ == "__main__":
    main()
