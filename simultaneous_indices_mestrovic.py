"""Join full- and half-exponent irregular indices *at the same prime*.

python3 simultaneous_indices_mestrovic.py twobillion.tar.bz2
Both tests in a row must refer to one original n. The full and half indices
are then k_full = 2*k_half (15) or 2*k_half-2 (16), modulo p-1.
"""
from argparse import ArgumentParser
from pathlib import Path

from missing_squareclasses import primary


def compatible(p, indices):
    keys = set(indices)
    return [(test,p,k,(2*k-off)%(p-1))
            for k in indices for test,off in ((15,0),(16,2)) if (2*k-off)%(p-1) in keys]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    args = parser.parse_args()
    last = 0
    rows = 0
    pairs = 0
    hits = []
    tail = b""
    for chunk in primary(args.table):
        lines = (tail+chunk).split(b"\n")
        tail = lines.pop()
        for line in lines:
            if not line.strip():
                continue
            ws = line.split()
            p = int(ws[0])
            if p<=last:
                raise ValueError("prime table not strictly ordered")
            last = p
            rows += 1
            pairs += len(ws)-1
            # Equality with the same irregular index would force k=0 or k=2.
            # Neither is an irregular index. The archive lists no index < 4.
            if len(ws)>=3:
                hits.extend(compatible(p,tuple(map(int,ws[1:]))))
            elif len(ws)==2 and ws[1] in (b"0",b"2"):
                raise ValueError("invalid single-index row")
    if tail.strip() or (rows,pairs,last) != (105_097_564,52_531_027,2_147_483_647):
        raise ValueError(f"incomplete prime/index table: {(rows,pairs,last)}")
    print(f"{rows} primes, {pairs} irregular pairs; branches (test, p, k_half, k_full):")
    for row in sorted(hits):
        print(*row)


if __name__ == "__main__":
    main()
