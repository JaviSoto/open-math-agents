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
from functools import partial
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


def moment_intervals(height, first, modulus):
    """Keep only lengths/midpoints that have another representative mod d."""
    largest_half = (height-first+1)//2
    for half in range(1, largest_half+1):
        if half-modulus < 1 and half+modulus > largest_half:
            continue
        for j in range(first, height+2-2*half):
            yield j, j+2*half-1
    for center in range(first, height+1):
        if center-modulus < first and center+modulus > height:
            continue
        for half in range(min(center-first, height-center)+1):
            yield center-half, center+half


def moment_plan(height, first, modulus):
    return tuple((j-first, k-first+1, -1 if j % 2 else 1, (j, k))
                 for j, k in moment_intervals(height, first, modulus))


def residues(height, first, power, step, offset, plans=None):
    if step*first-offset == 1:
        first += 1
    prefix = [0]
    for i in range(first, height+1):
        sign = -1 if i % 2 else 1
        value = pow(step*i-offset, -power, MODULUS)
        prefix.append((prefix[-1] + sign*value) % MODULUS)
    if plans is not None:
        for left, right, sign, interval in plans[first]:
            yield interval, (sign*(prefix[right]-prefix[left])) % MODULUS
        return
    for j in range(first, height+1):
        sign = -1 if j % 2 else 1
        base = prefix[j-first]
        for k in range(j, height+1):
            yield (j, k), (sign*(prefix[k-first+1]-base)) % MODULUS


def check_row(row, *, moments=False):
    height, first, power, step = row
    count = blocks = comparisons = 0
    equalities = []
    plans = None
    if moments and step > 1:
        modulus = step//gcd(step, power)
        starts = (1, 2) if first == 1 else (first,)
        plans = {start: moment_plan(height, start, modulus) for start in starts}
    for offset in range(step):
        if gcd(step, offset) != 1:
            continue
        count += 1
        seen = {}
        for interval, value in residues(height, first, power, step, offset, plans):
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
        if step > 1:
            direct = dict(residues(8, 1, power, step, offset))
            d = step//gcd(step, power)
            plans = {start: moment_plan(8, start, d) for start in (1, 2)}
            for interval, value in residues(8, 1, power, step, offset, plans):
                assert direct[interval] == value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--moment-prune", action="store_true",
                        help="skip half-lengths and midpoints with no other possible partner modulo u/gcd(u,m)")
    args = parser.parse_args()
    if args.height < 2 or args.height**3 >= MODULUS or args.workers < 1:
        parser.error("Use height at least two with height³ below the modulus, and a positive worker count")
    self_check()
    tuples = blocks = comparisons = 0
    bad = []
    verify = partial(check_row, moments=args.moment_prune)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for count, examined, possible, equalities in pool.map(verify, parameter_rows(args.height), chunksize=16):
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
