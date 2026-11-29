"""Count rank-(2,2,2) copies of the exact word (37,1,37) up to a last index.

Usage: uv run --with python-flint python bacher_prime_triples.py [X ...]
"""
import argparse
from math import gcd, isqrt

from flint import fmpq, fmpz


def primes_to(n):
    keep = bytearray(b"\x01") * (n + 1)
    keep[:2] = b"\x00\x00"
    for q in range(2, isqrt(n) + 1):
        if keep[q]:
            keep[q*q::q] = bytes((n - q*q) // q + 1)
    return keep


def good_cofactor(q, numerator):
    if q > 40:
        return numerator % q != 0
    n = 1 + 37*q
    return int((fmpq.bernoulli(n) / n).numerator) % q != 0


def count(X, direct=False):
    n = (X - 1) // 37
    prime = primes_to(n)
    num = int(fmpq.bernoulli(38).numerator)
    byte_length = (n // 36 + 8) // 8
    good = {}
    for residue in (13, 31):
        bits = bytearray(byte_length)
        for index, q in enumerate(range(residue, n + 1, 36)):
            if prime[q] and good_cofactor(q, num):
                bits[index // 8] |= 1 << (index % 8)
        good[residue] = int.from_bytes(bits, "little")
    first, middle = good[31], good[13]
    total = sum((first & (middle >> (v+1)) & (first >> (2*v+1))).bit_count()
                for v in range(max(0, (n - 67) // 72 + 1)))
    if direct:
        def original(q):
            n0 = 1 + 37*q
            return gcd(n0 - 1, int((fmpq.bernoulli(n0) / n0).numerator))
        # Factorization forces every increment to be 37 times a prime,
        # independent of the index congruences used by the bit calculation.
        word = {q: original(q) for q in range(3, n+1, 2) if prime[q]}
        triples = sum(word[q0] == 37 and word.get(q0+h) == 1 and word.get(q0+2*h) == 37
                      for q0 in word for h in range(1, (n-q0)//2+1))
        assert total == triples, (X, total, triples)
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="*", default=[100_000, 1_000_000, 10_000_000, 100_000_000])
    args = parser.parse_args()
    divisor = fmpz(154210205991661)
    assert divisor.is_prime() and divisor % 36 == 25
    assert fmpq.bernoulli(38) == fmpq(19*divisor, 6)
    assert all(good_cofactor(q, int(19*divisor)) for q in (13, 31))
    assert count(10_000, direct=True) > 0
    for cutoff in args.cutoffs:
        if cutoff < 100:
            parser.error("use a last-index cutoff of at least 100")
        print(f"{cutoff:,}: {count(cutoff):,}", flush=True)
