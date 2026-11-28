"""Test the two prime-local cubic half-exponent conditions for repeated factors.

Run: python3 cubic_half_repeated_15.py To163.gz
Source: https://people.reed.edu/~jpb/bernoulli/To163.gz (Buhler--Harvey).
"""
import argparse
import gzip
import hashlib
import re


def survivors(path):
    digest = hashlib.md5(usedforsecurity=False)
    entries = re.compile(rb"(\d+):(\d+),(\d+),(\d+)")
    hits = set()
    row_count = 0
    with gzip.open(path, "rb") as stream:
        for line in stream:
            digest.update(line)
            fields = line.partition(b";")[0].split()
            if not fields:
                continue
            p = int(fields[0])
            for field in fields[1:]:
                match = entries.fullmatch(field)
                if match is None:
                    raise ValueError(f"Malformed row at {p}: {field!r}")
                k, _, s, t = map(int, match.groups())
                row_count += 1
                if (2*s + (2*k+3)*(t-s)) % p == 0:
                    hits.add((p, k, s, t))
    if digest.hexdigest() != "a9b0eb7c97a5e9d2163936ea145d70a6":
        raise ValueError("Uncompressed table differs from the published reference.")
    return row_count, sorted(hits)


def complete_digit(p, k):
    # 2e+3 = n = 0 (mod p²); write e = k+(p-1)y.
    p2 = p*p
    y = (2*k+3)*pow(2*(1-p), -1, p2) % p2
    e = k+(p-1)*y
    assert (2*e+3) % p2 == 0
    p3 = p*p2
    return e, sum(pow(i, e, p3) for i in range(1, p)) % p3


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table")
    count, hits = survivors(parser.parse_args().table)
    print(f"{count} irregular pairs; {len(hits)} distinct compatible rows", flush=True)
    for row in hits:
        print("half", *row, flush=True)
    for p, k, _, _ in hits:
        e, residue = complete_digit(p, k)
        print("complete", p, k, e, residue, divmod(residue, p*p), flush=True)
