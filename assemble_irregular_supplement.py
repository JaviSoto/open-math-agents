"""Assemble the half-sum digits for the two gaps in the Buhler–Harvey file.

Pass both six-column outputs from certify_missing_digits.py followed by the
destination .tsv.gz. The SHA-256 of the prime/index/flag columns must match
the audit of the original tables. The result contains four tab-separated
integers per line in increasing (p,k) order: p, k, H_{k-1}/p, H_{k+p-2}/p,
where the final two integers are residues modulo p.
"""
from argparse import ArgumentParser
from collections import Counter
from gzip import GzipFile, decompress
from hashlib import sha256
from pathlib import Path

from missing_squareclasses import GAPS


def load(path, expected_count, expected_digest):
    ordered = []
    raw = sha256()
    for line in path.read_bytes().splitlines():
        p, k, full, half, s, t = map(int, line.split())
        raw.update(f"{p} {k} {full} {half}\n".encode("ascii"))
        if not any(lo < p < hi for lo, hi in GAPS) or not 0 < k < p-1 or k % 2:
            raise ValueError(f"not a gap irregular pair: {p}, {k}")
        if not (0 <= s < p and 0 <= t < p):
            raise ValueError(f"digit out of field at {p}, {k}")
        ordered.append((p, k, s, t))
    if len(ordered) != expected_count or raw.hexdigest() != expected_digest:
        raise ValueError(f"input coverage does not match its audited table: {path}")
    return ordered


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("selected", "complement", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    selected = load(args.selected, 5654, "76a4d893bbb85cc16b80944c9e7784b87469ea18300bf042178dc922c2f3eeea")
    complement = load(args.complement, 26630, "4c44971ed912aefd280ee4da89e5c3528940702ee69ef164c5200c153844572d")
    rows = sorted(selected + complement)
    if len({(p,k) for p,k,s,t in rows}) != len(rows):
        raise ValueError("the input sets overlap or contain duplicates")
    counts = Counter()
    for p,k,s,t in rows:
        counts["singular or degenerate"] += s == t
        counts["C13"] += (s+(k+3)*(t-s)) % p == 0
        counts["C16"] += (2*s+(2*k+1)*(t-s)) % p == 0
    print("Screens:", dict(counts))
    data = b"".join(("%d\t%d\t%d\t%d\n" % row).encode("ascii") for row in rows)
    with args.output.open("wb") as raw, GzipFile(filename="", fileobj=raw, mode="wb",
                                                compresslevel=9, mtime=0) as compressed:
        compressed.write(data)
    packed = args.output.read_bytes()
    if decompress(packed) != data:
        raise ValueError("gzip readback differs from generated digits")
    print(f"{len(rows)} pairs on {len({row[0] for row in rows})} irregular primes")
    print("tsv SHA-256:", sha256(data).hexdigest())
    print("gzip SHA-256:", sha256(packed).hexdigest(), "bytes:", len(packed))


if __name__ == "__main__":
    main()
