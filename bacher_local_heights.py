"""Check finite instances of the branch formula, orbit bound, and squarefree interval.

Run with python-flint. The optional argument is the published A326727 b-file.
"""
import argparse
from functools import cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path

from flint import fmpq, fmpz, fmpz_poly


def valuation(n, p):
    if n == 0:
        raise ValueError("valuation of zero")
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


@cache
def moment(p, k, a):
    """p B_(1,omega^(k-1)) modulo p^(a+1), divided by p."""
    modulus = p ** (a + 1)
    exponent = 1 + (k - 1) * p ** a
    total = sum(pow(t, exponent, modulus) for t in range(1, p)) % modulus
    assert total % p == 0
    return total // p


def local_checks():
    comparisons = 0
    hits = []
    # The larger indices exercise actual irregular pairs, not just units.
    for n in [*range(2, 802, 2), 1148, 2538, 3754, 5994]:
        quotient = gcd(n - 1, int((fmpq.bernoulli(n) / n).p))
        for prime, a in fmpz(n - 1).factor():
            p = int(prime)
            k = n % (p - 1)
            predicted = gcd(p**a, moment(p, k, a)) if k else 1
            assert predicted == gcd(quotient, p**a), (n, p, k)
            comparisons += 1
            if predicted > 1:
                hits.append((n, p, k))
    assert (1148, 37, 32) in hits and (2538, 59, 44) in hits
    print(f"original Q: {comparisons} local checks; nonunit examples {hits}")


def norm_checks():
    orbit_count = 0
    for p in range(5, 200):
        if not fmpz(p).is_prime():
            continue
        g = next(g for g in range(2, p)
                 if len({pow(g, j, p) for j in range(p - 1)}) == p - 1)
        residues = fmpz_poly([pow(g, j, p) for j in range(p - 1)])
        orbits = {}
        for k in range(2, p - 1, 2):
            b = (p - 1) // gcd(k - 1, p - 1)
            z = moment(p, k, 2)
            assert z != 0, (p, k)
            orbits[b] = orbits.get(b, 0) + valuation(z, p)
        for b, height in orbits.items():
            phi = fmpz_poly.cyclotomic(b)
            # Norm of p*B_(1,chi), using the exact integer resultant.
            actual = valuation(int(phi.resultant(residues)), p) - phi.degree()
            assert actual + (b == p - 1) == height
            if b < p - 1:
                assert height < phi.degree()
            orbit_count += 1
    print(f"exact cyclotomic norms: {orbit_count} orbits for odd primes 5..199")


def squarefree_bound(table):
    raw = table.read_bytes()
    digest = sha256(raw).hexdigest()
    expected = "2e26d72f1cf997532922c891f03966f5549f1b0cfd0b8bd719a28d3cbbb4f5c0"
    if digest != expected:
        raise ValueError(f"unexpected A326727 b-file SHA-256: {digest}")
    rows = []
    for line in raw.splitlines():
        if not line or line.startswith(b"#"):
            continue
        item = int(line.split()[1])
        if item < 0:
            rows.append([])
        rows[-1].append(abs(item))
    low = 2**31
    known = []
    for j, row in enumerate(rows):
        assert prod(row) == abs(int(fmpq.bernoulli(2*j).p)), j
        assert all(p == 1 or fmpz(p).is_prime() for p in row), j
        known += [((2*j - 1)*p*p + 1, 2*j, p) for p in row if p > low]
    min_prime = low + 1
    while not fmpz(min_prime).is_prime():
        min_prime += 1
    first_uncovered = 2 * len(rows)
    cutoff = min(min(known)[0], (first_uncovered - 1)*min_prime**2 + 1)
    print(f"verified B_0 through B_{first_uncovered - 2}; "
          f"minimum over covered indices: {min(known)}")
    print(f"least prime above 2^31 = {min_prime}; Q(N) squarefree for N < {cutoff}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("factor_table", nargs="?", type=Path)
    args = parser.parse_args()
    local_checks()
    norm_checks()
    if args.factor_table:
        squarefree_bound(args.factor_table)
