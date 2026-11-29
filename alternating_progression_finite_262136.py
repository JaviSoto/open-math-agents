"""Exhaust the parameters of Sun's A262136(ii) through a fixed endpoint.

Run `python3 alternating_progression_finite_262136.py 32 --workers 8`.
The two analytic reductions are m < j for m >= 2 (j is the earlier
start) and u/gcd(u,m) <= N-j. Equal starts and the admissible unit singleton
cannot collide. We compare normalized positive magnitudes modulo a prime;
any equal residues are checked with exact rational arithmetic.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import gcd


MODULUS = 2**61-1


def parameter_rows(height):
    for power in range(1, height):
        first = power + 1 if power > 1 else 1
        # We need distinct starts. A lone start after the reduction is empty.
        if first >= height:
            continue
        displacement = height - first
        for step in range(1, power*displacement+1):
            if max(step, power) > 1 and step // gcd(step, power) <= displacement:
                yield height, first, power, step


def magnitude(step, offset, power, first, last):
    return sum(Fraction((-1)**(i-first), (step*i-offset)**power)
               for i in range(first, last+1))


def residues(height, first, power, step, offset):
    if step*first-offset == 1:
        first += 1
    prefix = [0]
    for i in range(first, height+1):
        sign = -1 if i % 2 else 1
        value = pow(step*i-offset, -power, MODULUS)
        prefix.append((prefix[-1] + sign*value) % MODULUS)
    for j in range(first, height+1):
        sign = -1 if j % 2 else 1
        base = prefix[j-first]
        for k in range(j, height+1):
            yield (j, k), (sign*(prefix[k-first+1]-base)) % MODULUS


def check_row(row):
    height, first, power, step = row
    count = blocks = comparisons = 0
    equalities = []
    for offset in range(step):
        if gcd(step, offset) != 1:
            continue
        count += 1
        seen = {}
        for interval, value in residues(height, first, power, step, offset):
            blocks += 1
            existing = seen.get(value)
            if existing is None:
                seen[value] = [interval]
                continue
            for old in existing:
                comparisons += 1
                if magnitude(step, offset, power, *old) == magnitude(step, offset, power, *interval):
                    equalities.append((step, offset, power, old, interval))
            existing.append(interval)
    return count, blocks, comparisons, equalities


def self_check():
    # The excluded ordinary harmonic case has the exact 2,3 versus 6 collision.
    exact = check_row((7, 1, 1, 1))[-1]
    assert (1, 0, 1, (2, 3), (6, 6)) in exact
    # Verify the prefix convention against rational arithmetic on small rows.
    for step, offset, power in [(1, 0, 2), (2, 1, 1), (3, 1, 3), (4, 3, 2)]:
        for interval, value in residues(8, 1, power, step, offset):
            exact_value = magnitude(step, offset, power, *interval)
            assert value == exact_value.numerator * pow(exact_value.denominator, -1, MODULUS) % MODULUS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if args.height < 2 or args.height**3 >= MODULUS or args.workers < 1:
        parser.error("Use height at least two with height³ below the modulus, and a positive worker count")
    self_check()
    tuples = blocks = comparisons = 0
    bad = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for count, examined, possible, equalities in pool.map(check_row, parameter_rows(args.height), chunksize=16):
            tuples += count
            blocks += examined
            comparisons += possible
            bad.extend(equalities)
    print(f"N={args.height} parameters={tuples:,} blocks={blocks:,} equal residues={comparisons:,} equal sums={len(bad):,}")
    for equality in bad:
        print(equality)
    return bool(bad)


if __name__ == "__main__":
    raise SystemExit(main())
