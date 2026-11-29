"""Check the corrected Luca–Najman table and filter its consecutive smooth windows.

Run python3 check_prime_complete_smooth.py, or give an existing copy of oddsort.txt.
The integer computations do not need any third-party packages.
"""

from hashlib import sha256
from math import prod
from pathlib import Path
import sys
from urllib.request import Request, urlopen

SOURCE = "https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt"
SHA = "035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380"
PRIMES = tuple(p for p in range(2, 100) if all(p % j for j in range(2, p)))


def support(value):
    factors = []
    for p in PRIMES:
        if value % p == 0:
            factors.append(p)
            while value % p == 0:
                value //= p
    if value != 1:
        raise ValueError("Entry has a prime factor exceeding 97")
    return factors


def audit(data):
    digest = sha256(data).hexdigest()
    if digest != SHA:
        raise ValueError(f"Unexpected table SHA-256: {digest}")
    rows = [int(line) for line in data.splitlines() if line.strip()]
    if len(rows) != 13_374 or len(set(rows)) != len(rows):
        raise ValueError("The corrected odd table has 13,374 distinct values")
    pairs = set()
    for x in rows:
        assert x > 1 and x % 2 == 1
        support(x*x - 1)
        pairs.add((x-1)//2)
    print(f"Corrected odd table: {len(rows)} rows; maximum pair start {max(pairs)}")
    for width, probes, bound in [(3, (31, 71, 79), 13), (4, (23, 47, 71), 7)]:
        for ell in probes:
            assert all(pow(-j, (ell-1)//2, ell) == ell-1 for j in range(1, width))
        for p in PRIMES:
            if p <= bound:
                assert sum(pow(p, (ell-1)//2, ell) == ell-1 for ell in probes) % 2 == 0
        candidates = [m for m in pairs if all(m+j in pairs for j in range(1, width-1))]
        hits = []
        for m in sorted(candidates):
            factors = support(prod(range(m, m + width)))
            if factors == list(PRIMES[:len(factors)]):
                hits.append(m)
        print(f"Width {width}: {len(candidates)} smooth windows, max {max(candidates)}; "
              f"prime-complete starts {hits}")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with urlopen(Request(SOURCE, headers={"User-Agent": "PrimeCompleteWindows/1.0"}),
                     timeout=30) as source:
            data = source.read()
    elif len(sys.argv) == 2:
        data = Path(sys.argv[1]).read_bytes()
    else:
        raise SystemExit("Usage: python3 check_prime_complete_smooth.py [oddsort.txt]")
    audit(data)
