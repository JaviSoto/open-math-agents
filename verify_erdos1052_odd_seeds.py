"""Verify every progression obstruction without the scanner's order sieve.

Usage: python3 verify_erdos1052_odd_seeds.py erdos1052-odd-seed-certificate.tsv
Checks that each row really excludes every odd a divisible by its first
column in the unitary-perfect branch whose only repeated odd prime is 3^5.
"""
import argparse
from collections import Counter
from functools import cache
from math import isqrt


@cache
def trial_primes(limit):
    remaining = bytearray(b"\x01") * (limit + 1)
    remaining[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if remaining[p]:
            remaining[p*p::p] = b"\x00" * ((limit - p*p) // p + 1)
    return [p for p, is_prime in enumerate(remaining) if is_prime]


@cache
def factors(value):
    counts = Counter()
    # Round up to a power of two so many independent rows reuse one trial list.
    limit = 1 << isqrt(value).bit_length()
    for candidate in trial_primes(limit):
        if candidate * candidate > value:
            break
        while value % candidate == 0:
            counts[candidate] += 1
            value //= candidate
    if value > 1:
        counts[value] += 1
    return counts


def verify(order, repeated, first, second, claimed_threes, seeds):
    if order <= 0 or order % 2 == 0 or len(seeds) != len(set(seeds)):
        raise ValueError(f"Invalid odd divisor or duplicate seeds: {order}")
    if any(factors(p) != {p: 1} or pow(2, order, p) != p - 1 for p in seeds):
        raise ValueError(f"Invalid seed in row {order}")
    pending = {61, *seeds} - {3}
    ordinary = set()
    while pending:
        source = pending.pop()
        ordinary.add(source)
        pending.update(set(factors(source + 1)) - {2, 3} - ordinary)

    if repeated:
        if repeated < 5 or factors(repeated) != {repeated: 1}:
            raise ValueError(f"Invalid repeated prime in row {order}")

        def divisible(source, modulus):
            if source == 0:
                return pow(2, order, modulus) == modulus - 1
            if source == 3:
                return 244 % modulus == 0
            return source in ordinary and (source + 1) % modulus == 0

        valid = (divisible(first, repeated**2) if first == second else
                 divisible(first, repeated) and divisible(second, repeated))
        if not valid:
            raise ValueError(f"Neither a repeated source nor a square in row {order}")
        return "Repeated prime"

    # For odd a, v_3(2^a+1) = 1+v_3(a), and v_3(a) >= v_3(order).
    threes = 1 + factors(order)[3] + sum(factors(p + 1)[3] for p in ordinary)
    if threes != claimed_threes or threes <= 5:
        raise ValueError(f"Invalid 3-adic count in row {order}: {threes}")
    return "3-adic excess"


def replay(path):
    counts = Counter()
    last = 0
    with open(path, encoding="ascii") as source:
        for line in source:
            order, repeated, first, second, threes, seeds = line.rstrip("\n").split("\t")
            order = int(order)
            if order <= last:
                raise ValueError("Rows must have strictly increasing divisors")
            last = order
            seed_list = [int(s) for s in seeds.split(",") if s]
            counts[verify(order, int(repeated), int(first), int(second), int(threes), seed_list)] += 1
    if not counts:
        raise ValueError("The certificate is empty")
    print(f"{counts.total()} checked rows: {dict(counts)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    replay(parser.parse_args().certificate)
