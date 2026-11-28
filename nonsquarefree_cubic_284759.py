"""Test the sole exceptional small repeated factor in a finite range.

For n=6263²m the multiplicity test fixes m=3289 mod 6262. Sieve the
cofactors on this progression, then test the first irregular index at
each prime factor. Distinguish missing table rows from recorded regular
primes. The default upper endpoint is the square of the first missing
prime, making the complementary large-repeated-prime case automatic.
"""
from argparse import ArgumentParser
import gzip
from hashlib import md5
from math import gcd, isqrt
import tarfile


def cofactors(limit):
    p = 6263
    start, step = 3289, 6262
    top = limit // (p*p)
    size = max(0, (top-start)//step + 1)
    rem = [start + i*step for i in range(size)]
    factors = [[] for _ in rem]
    primes = bytearray(b"\1") * (isqrt(top) + 1)
    for q in range(2, len(primes)):
        if not primes[q]:
            continue
        if q*q < len(primes):
            primes[q*q::q] = bytes(1 + (len(primes)-1-q*q)//q)
        if gcd(step, q) != 1:
            assert start % q
            continue
        for i in range(-start*pow(step, -1, q) % q, size, q):
            factors[i].append(q)
            while rem[i] % q == 0:
                rem[i] //= q
    for i, tail in enumerate(rem):
        if tail > 1:
            factors[i].append(tail)
        m = start + i*step
        if m % p:   # A third factor 6263 is already excluded.
            yield m, factors[i]


def hho_rows(source, needed):
    rows, wolstenholme, initial = {}, [], []
    digest = md5(usedforsecurity=False)
    counts = [0]*10
    previous = 1
    with tarfile.open(source, mode="r|bz2") as archive:
        for entry in archive:
            if entry.name != "twobillion/indices.txt" or not entry.isfile():
                continue
            with archive.extractfile(entry) as table:
                for line in table:
                    digest.update(line)
                    cells = line.split()
                    if not cells:
                        continue
                    q = int(cells[0])
                    if not previous < q < 2**31:
                        raise ValueError(f"Unexpected prime order: {previous}, {q}")
                    previous = q
                    counts[len(cells)-1] += 1
                    if q in needed:
                        rows[q] = {int(k) for k in cells[1:]}
                    if q < 59 and len(cells)>1:
                        initial.append(q)
                    if len(cells)>1 and str(q-3).encode() in cells[1:]:
                        wolstenholme.append(q)
            break
    if digest.hexdigest() != "1058f8add5f70c71d578c7cd87e00a7e":
        raise ValueError("Hart–Harvey–Ong's full indices checksum disagrees.")
    if counts != [63751120,31873681,7963496,1326171,165211,16410,1384,86,4,1]:
        raise ValueError(f"Unexpected irregularity census: {counts}")
    if initial != [37] or wolstenholme != [16843, 2124679]:
        raise ValueError(f"Unexpected auxiliary rows: {initial}, {wolstenholme}")
    if needed != rows.keys():
        raise ValueError(f"{len(needed - rows.keys())} required prime-factor rows are missing")
    return rows


def bh_rows(source, needed):
    rows = {}
    hasher = md5(usedforsecurity=False)
    with gzip.open(source, "rb") as table:
        for line in table:
            hasher.update(line)
            cells = line.partition(b";")[0].split()
            if cells and (q := int(cells[0])) in needed:
                row = {int(c.partition(b":")[0]) for c in cells[1:]}
                if q in rows and rows[q] != row:
                    raise ValueError(f"Inconsistent duplicate prime {q}")
                rows[q] = row
    if hasher.hexdigest() != "a9b0eb7c97a5e9d2163936ea145d70a6":
        raise ValueError("Reference table did not match the published checksum")
    return rows


def scan(limit, source, hho):
    p = 6263
    jobs = list(cofactors(limit))
    needed = {q for _, factors in jobs for q in factors}
    rows = (hho_rows if hho else bh_rows)(source, needed)
    survivors = []
    for m, factors in jobs:
        e = p*p*m-3
        if all(q not in rows or e%(q-1) in rows[q] for q in factors):
            survivors.append((m, factors, [q for q in factors if q not in rows]))
    return len(jobs), len(needed), survivors


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table")
    parser.add_argument("--hho", action="store_true",
                        help="Use the complete Hart–Harvey–Ong archive through 2³¹.")
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    limit = args.limit if args.limit is not None else ((6263**2*2**31 if args.hho else 63_917_461**2)-1)
    count, primes, survivors = scan(limit, args.table, args.hho)
    print("limit", limit, "cofactors", count, "distinct primes", primes)
    for row in survivors:
        print("survivor", row)
    print("survivor count", len(survivors))
