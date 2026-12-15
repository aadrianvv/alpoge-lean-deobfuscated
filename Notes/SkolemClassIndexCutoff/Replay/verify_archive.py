"""Authenticate and compare the literal archive blocks used by the local replay."""
import argparse
from hashlib import sha1, sha256
from pathlib import Path
import re
from urllib.request import urlopen


ARCHIVE = ("https://raw.githubusercontent.com/Deicyde/alpoge-dec14/"
           "e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/")
# Complete-file byte size, Git blob ID and SHA-256, not just excerpt hashes.
MEMBERS = {
    "M28172": (4631, "634b6b0398af3c4313d53d8a594cf6586c4ce184",
        "3dcbd9f101fd8b9fb4652ec9dc44858c7cd314c852c95a4aed332a6f0c8b0e7d"),
    "M37901": (3834, "b2c570378741995ad5160c1f0c613603f651d089",
        "ba6ab675b748307f35423396f6fc2a004541b5f2ea9901c5369d23b3053f2c48"),
    "M40951": (1938, "2f8ac3ee8be5a0d5d3d30354a2f3bc2be88b755e",
        "a4ad085f656d5fc9fd10e7c1c2b86caa8fb0f00cbbf35d6eda5719f13811e116"),
    "M44426": (8504, "be5a05d48885412e957a268bf74fe181c9b80878",
        "73d38211439087192b5a7391463960f174ba27d8f33921b5b24eb020cb9c1ded"),
    "M47247": (4713, "fa494d0c780dc928f7b16b21c9beb46e6d1933c1",
        "f4bb2b8fe592251d66535256e8f2c6b92c3b642dc0c11ea35d172454dfd34d19"),
    "M55551": (2776, "dd127754d6ed838c52f5cc72245387aec1983909",
        "b41e3f7104ed10cd995aa4ac217b4904e6e1d565d21c5a6cc6bc692c9344dcff"),
    "M75280": (6736, "72eb2db6f0da4ad18d1abb75193a4d684ec691af",
        "de073d6569dc7c9160a14b77bf177397c93133b3329d7b3a0aeac7a5f991d8e0"),
    "M97121": (2335, "b0dcd64ddcb903f011b3eb34e6a71fb08190f4f8",
        "f0c6d84e5fb75bdfaa2096a8ea899ce8a8b90520d503f71314f916370db106d9"),
}
SLICES = (
    ("M47247", 10, 21),
    ("M44426", 86, 96),
    ("M44426", 99, 99),
    ("M44426", 139, 141),
    ("M44426", 144, 144),
    ("M37901", 68, 68),
    ("M40951", 17, 21),
    ("M40951", 26, 43),
    ("M75280", 73, 79),
    ("M97121", 10, 49),
    ("M55551", 10, 68),
    ("M28172", 18, 23),
    ("M28172", 46, 54),
    ("M28172", 46, 49),
    ("M28172", 55, 86),
    ("M28172", 46, 86),
)
BLOCK = re.compile(rb"^-- ARCHIVE BEGIN (M\d{5}):(\d+)-(\d+)\n(.*?)^-- ARCHIVE END\n", re.M | re.S)


def authenticate(name, raw):
    size, blob, digest = MEMBERS[name]
    if len(raw) != size or sha256(raw).hexdigest() != digest:
        raise ValueError(f"{name}: wrong complete archive member")
    if sha1(f"blob {size}\0".encode() + raw).hexdigest() != blob:
        raise ValueError(f"{name}: wrong Git blob")
    return raw.splitlines(keepends=True)


def verify(fixture, sources):
    if set(sources) != set(MEMBERS):
        raise ValueError("Incomplete set of original archive members")
    lines = {name: authenticate(name, raw) for name, raw in sources.items()}
    blocks = list(BLOCK.finditer(fixture))
    if (fixture.count(b"\n-- ARCHIVE BEGIN ") != len(SLICES)
            or fixture.count(b"\n-- ARCHIVE END\n") != len(SLICES)):
        raise ValueError("Incomplete archive block markers")
    got_slices = tuple((m[1].decode(), int(m[2]), int(m[3])) for m in blocks)
    if got_slices != SLICES:
        raise ValueError("Wrong set or order of archive blocks")
    for marker, (name, first, last) in zip(blocks, SLICES, strict=True):
        expected = lines[name][first - 1:last]
        if len(expected) != last - first + 1 or b"".join(expected) != marker[4]:
            raise ValueError(f"{name}:{first}–{last}: nonliteral comparison block")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--source-dir", type=Path, help="unpacked Arithmetic/project-03/src/P")
    source.add_argument("--fetch", action="store_true", help="read the pinned public archive mirror")
    args = parser.parse_args()
    members = {}
    for name, (size, _, _) in MEMBERS.items():
        path = f"{name}.lean"
        if args.fetch:
            with urlopen(ARCHIVE + path, timeout=30) as stream:
                members[name] = stream.read(size + 1)
        else:
            with (args.source_dir / path).open("rb") as stream:
                members[name] = stream.read(size + 1)
    verify(Path(__file__).with_name("OriginalPassages.lean").read_bytes(), members)
    print(f"Authenticated {len(members)} original members and {len(SLICES)} exact archive blocks")


if __name__ == "__main__":
    main()
